-- Prove2me | Theorems.hex_50.hex_fc.Thm_TCS500_Atlas_TCS7236
-- name    : TCS500.Atlas.TCS7236
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:36.434703+00:00
-- url     : https://prove2.me/theorems/50fc70f4-4e0d-5aed-b840-658cfd771f68
-- title:
--   Polynomial-time private release of all marginals (TCS-7236)
-- statement:
--   Do there exist an integer $C\ge1$, a function $\alpha:\mathbb N_{\ge2}\to[0,1]$ with $\lim_{d\to\infty}\alpha(d)=0$, a uniform randomized mechanism $M$, and a uniform deterministic evaluator $E$ satisfying the following statement? For every integer $d\ge2$, put $n=d^{C}$. For every explicitly given database $D\in(\{0,1\}^{d})^{n}$, $M(d,D)$ runs in worst-case time polynomial in $n+d$, satisfies $(1,1/(100n^{2}))$-differential privacy under replacement of one row, and outputs a finite binary synopsis $S$. With probability at least $2/3$ over $M$'s random bits, this one synopsis satisfies
--
--   $$
--   \left|E(d,S,J,a)-q_{J,a}(D)\right|\le\alpha(d)
--   $$
--
--    simultaneously for every $J\subseteq[d]$ and $a\in\{0,1\}^{J}$. The evaluator runs in worst-case time polynomial in $d+|S|$, outputs a binary-encoded rational, and has no further access to the database. The synopsis may be arbitrary: it need not be synthetic data or describe a consistent probability distribution.
--
--   $[d]=\{1,\ldots,d\}$. A marginal query $(J,a)$ asks for the fraction of rows agreeing with the assignment $a$ on the coordinates in $J$:
--
--   $$
--   q_{J,a}(D)=\frac{1}{n}\sum_{i=1}^{n}\mathbf 1\{\forall j\in J,\ D_{ij}=a_j\}.
--   $$
--
--    All orders $0\le|J|\le d$ are included; the empty query equals one. Each query can be encoded as a length-$d$ word over $\{*,0,1\}$, indicating omitted coordinates or required bits; fix any constant-length binary encoding of these symbols. Thus there are $3^{d}$ queries with descriptions of length $O(d)$. The database is an ordered $n$-by-$d$ bit matrix. For every ordered pair of equal-size databases $D,D'$ differing at one row and every set $O$ of binary output strings, privacy requires
--
--   $$
--   \Pr[M(d,D)\in O]\le e\Pr[M(d,D')\in O]+1/(100n^{2}).
--   $$
--
--    It is a guarantee on the whole synopsis distribution. $M$ and $E$ are ordinary classical multitape Turing machines with no advice, oracle or shared private database state; $M$ uses independent fair bits. One fixed polynomial bounds its time, output length and number of random bits on every execution. One fixed polynomial bounds the evaluator's time on every valid query and synopsis. The probability of simultaneous accuracy is required separately for every database, with no input-distribution promise. All of $C,\alpha,M,E$ and their polynomial bounds are chosen before $d,D$. The convergence condition means that for every real $\eta>0$, there is $d_0$ such that $\alpha(d)\le\eta$ for all $d\ge d_0$; no computable convergence rate or procedure for evaluating $\alpha$ is required. Error is an absolute error in a row fraction in $[0,1]$, not in the unnormalized count. These are the concrete synopsis, privacy and sample-size conventions already selected for this card in September 2026; they are not claimed equivalent to every interactive or fixed-order variant of the source question.
--
--   Prove this existence statement or its logical negation in Lean. A positive answer must exhibit the fixed uniform machines, exponent, polynomial resource bounds and vanishing error function and prove both privacy and simultaneous accuracy on every valid database. A negative answer must exclude all such choices; hardness only under an unproved cryptographic assumption proves the corresponding conditional obstruction, not the unconditional negation. Fixed positive error, accuracy only for most queries or typical databases, a polynomial number of interactive queries, or a runtime polynomial in the exponential number of all query answers does not meet the stated criterion. The target is the existence of a vanishing-error polynomial-time synopsis, rather than a numerical value requiring additive $1/100$ determination.
-- source:
--   TCS-7236, Polynomial-time private release of all marginals, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7236. Salil Vadhan The Complexity of Differential Privacy, March 14, 2017 author manuscript: §7.3 and Open Problem 7.8 on p. 65; Theorem 6.12 distinguishes synthetic-data hardness. The published chapter renumbers the open question as 7.7.8. Checked local author PDF; former imported URL was https://projects.iq.harvard.edu/files/privacytools/files/complexityprivacy_1_01.pdf https://salil.seas.harvard.edu/publications/complexity-differential-privacy. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Crypto.lean (Atlas500.B.tcs7236).

import Definitions.hex_55.hex_1d.Def_TCS500_B_Crypto

theorem TCS500.Atlas.TCS7236 :
    Atlas500.B.tcs7236 := by sorry
