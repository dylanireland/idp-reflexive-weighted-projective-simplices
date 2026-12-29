# A conjectured classification of IDP reflexive weighted projective space simplices is false

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

B. Braun, R. Davis, D. Hanely, M. Lane and L. Solus [1] study lists of positive whole numbers for which a
certain solid body has two special properties. They conjectured that two pieces of information belong to
exactly one such list: how often each number occurs in it, and which of its numbers divide which others. The
paper in this repository, [paper.tex](paper.tex), is about the two ways in which this fails. Sometimes there is no
such list, which is new here. Sometimes there are two or more. That was known before: an example was posted in
September 2026 without a proof [5], and three others were published with a proof on 1 December 2026 [6].

The paper is on Hexagon: [hexagon:2612.10482](https://hexagonmath.org/2612.10482).

## The question

Take a list of positive whole numbers, for example (3, 6, 20, 30). It has four entries, so it describes a
body in a space with four coordinates. Its five corners are (1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1) and
(-3,-6,-20,-30). Points whose coordinates are whole numbers are called lattice points.

The body can have two properties.

- Reflexive: every number of the list divides 1 plus the sum of the list. Here the sum is 59, and 3, 6, 20
  and 30 divide 60. (The usual definition is about the dual body. That it comes down to this is a theorem of
  Conrads [4].)
- IDP, short for integer decomposition property: if the body is made k times as large, every lattice point
  in the large body is a sum of k lattice points of the original body. This has to be true for k = 2, 3, 4
  and so on.

If a list has at most three different numbers, all cases with both properties are known. Say how often the
smallest number occurs, how often the second smallest, and so on, and say which of these numbers divide
which others. Then there is always exactly one list with both properties. The conjecture says that this is
still true for four or more different numbers, as long as at least one of them divides another one.

## The answer

The conjecture is false for four different numbers and for every larger number of them.

Two lists with the same data:

| | 3, 6, 20, 30 | 3, 12, 32, 48 |
| --- | --- | --- |
| 1 plus the sum | 60 | 96 |
| the first number divides | the second and the fourth | the second and the fourth |
| the second number divides | the fourth | the fourth |
| the third number divides | none of the others | none of the others |

Both lists have both properties, and no third list with both properties has the same data.

Data without a list: there are five different numbers, the largest occurs twice and the others once. The
first number divides the third and the fourth, the second divides the third and the fifth, and there are no
other divisibilities. No list with these data has both properties. The same is true if the fourth and the
fifth number change their roles.

Every example can be extended by a new largest number, namely 1 plus the sum of the list, and the new number
may occur any number of times. So there are such examples for all larger numbers of different entries. What
was known about at most three different numbers is not affected.

## What may still be true

In all cases that were computed there is at most one list if the fourth number and all later ones occur at
least twice each. This was checked for four different numbers, none of which occurs more than four times,
and for five different numbers, none of which occurs more than three times. Whether it is always true is an
open question.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about ten seconds. The program knows only
the definitions. For the two lists above it finds all lattice points of the body and of the bodies that are
two, three and four times as large, and it tests that they are sums as required. It also goes through all
reflexive bodies with the data of the second example, 20 of them, and finds a lattice point in each that is
no such sum. The last line has to be CONFIRMED.

    python3 second_check.py

This takes a few seconds. It shares no code with the first program and checks the tables and the steps of the
proofs in the paper. The proofs are short and do not need a computer. Both programs read
[examples.json](examples.json) and run on GitHub after every change.

    cc -O2 -o search search.c
    ./search 600 100000 1 1 1 2

This does the computation behind the open question for one choice of multiplicities, here 1, 1, 1, 2. The
results for all cases mentioned above are in [search_results.txt](search_results.txt).

## Earlier work

- That two lists can have the same data was known before. A comment of 18 September 2026 in the GitHub
  project trureturing [5] has the same example, (3, 6, 20, 30) and (3, 12, 32, 48), without a proof. The
  collection solved-conjectures [6] has three lists with the same data, (2, 9, 24, 36), (5, 9, 30, 45) and
  (4, 15, 40, 60), since 1 December 2026, with a proof and a proof in Lean, and extends them to longer lists.
- Neither of the two mentions data without a list. That part is new here, as far as a search on 24 December
  2026 could tell, and so are the data with exactly two lists. The thesis of D. Hanely (University of
  Kentucky, 2022), which treats the same subject, could not be read for it. If you know of an earlier answer,
  please open an issue.
- Braun, Davis and Solus [2] found the criterion for IDP that is used here and all lists with at most two
  different numbers. The lists with three different numbers are the main theorem of [1].
- The first version of [1] on arXiv, of March 2021, only asks whether there is at most one list for given
  data. The second version, of November 2022, has the conjecture for all data. The version in the journal
  asks that at least one number divides another one. The examples here answer all three.
- That a list can be extended by a new largest number in this way, and that the new number can be taken away
  again, is due to Braun and Davis [3] and to Braun, Davis and Solus [2].

How the work was made is stated in the Acknowledgments of the paper.

1. B. Braun, R. Davis, D. Hanely, M. Lane and L. Solus, [The integer decomposition property and weighted
   projective space simplices](https://doi.org/10.5281/zenodo.12167579), *Integers* 24 (2024), #A60, also
   [arXiv:2103.17156](https://arxiv.org/abs/2103.17156). The conjecture is Conjecture 1 there.
2. B. Braun, R. Davis and L. Solus, [Detecting the integer decomposition property and Ehrhart unimodality in
   reflexive simplices](https://arxiv.org/abs/1608.01614), *Advances in Applied Mathematics* 100 (2018),
   122-142.
3. B. Braun and R. Davis, [Ehrhart series, unimodality, and integrally closed reflexive
   polytopes](https://arxiv.org/abs/1403.5378), *Annals of Combinatorics* 20 (2016), 705-717.
4. H. Conrads, [Weighted projective spaces and reflexive
   simplices](https://doi.org/10.1007/s002290100235), *Manuscripta Mathematica* 107 (2002), 215-227.
5. The Omega Institute, trureturing, [comment of 18 September 2026 in issue
   7333](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5733245266), GitHub.
6. foraevum, solved-conjectures, [Three simplices contradict Conjecture
   1](https://github.com/foraevum/solved-conjectures/tree/0b17344257dab683b70635920880c52908b6a2a5/results/braun-solus-2024-conj-1),
   GitHub, 1 December 2026.

## License and citation

Programs: MIT License. Paper, text and data: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
