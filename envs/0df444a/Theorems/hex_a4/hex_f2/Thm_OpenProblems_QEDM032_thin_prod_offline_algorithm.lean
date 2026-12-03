-- Prove2me | Theorems.hex_a4.hex_f2.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-02T22:22:14.072393+00:00
-- url     : https://prove2.me/theorems/a4f252e3-bdda-5018-a8a9-f2bfdfbd0cbc
-- title:
--   QED-M032: the pruned five-term recursion computes the requested entries within the operation profile
-- statement:
--   **The pruned five-term recursion computes the requested entries within the operation profile.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`: $\varepsilon>0$, $c>1$, $0<y<1$, $0<\gamma$, $f(y)<0$, $b_c(y)<0$, $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$. Then for every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a constant $C>0$ such that, on every thin-product instance with $1\le D\le N^\varepsilon$, entries of absolute value at most $N^K$ and at most $N^2/\sqrt D$ requested pairs, and for every admissible word size, $A$ halts within
--   $$
--   \left\lfloor C\cdot \mathrm{offlineCost}(c,y,N,D,|W|)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   The program is the one in the proof of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5, pp. 14--16. It pads $D$ to $4^m$, computes the $2m+1$ encodings of all row and column bands, and for every tile runs the pruned recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the five-term partial-product tensor, returning the product $\Pi(\tau)$ at every leaf. By Majdoddin, arXiv:2610.17420, Theorem 5.1 and Section 6, and Alman--Vassilevska Williams, arXiv:2610.06783, Lemma 10, this computes exactly the wanted entries, visits exactly the leaves that contribute to the requested output strings, and uses $O(L^2)$ operations per visited leaf. The case $D=1$ is the trivial routine that multiplies the single row and column entry for each requested pair; it is absorbed by the additive constant.
--
--   Since $c$ is fixed before the program, the program may hardcode the integer $\lceil c\rceil$ and use the level count $L'=\lceil c\rceil m$, which is at least $L=\lceil cm\rceil$ and at most $(\lceil c\rceil/c)L$; the cost at $L'$ is at most a constant factor of the cost at $L$, absorbed into $C$. Thus the statement does not require the program to compute the real ceiling $\lceil cm\rceil$.
--
--   **Formalization Note.** `offlineCost` is the sum of `leafOps`, `encodingOps` and `setupOps` from `Definitions.Def_QED_M032_OfflineConstruction`; its three summands are bounded in the sibling children `thin_prod_offline_leaf_analysis` and `thin_prod_offline_encoding_analysis`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

namespace OpenProblems.QEDM032
theorem thin_prod_offline_algorithm (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ ∀ (x : ThinInst ε K) (w : ℕ),
      WROK A.wc (x.enc) w →
      ∃ out : List ℕ,
        RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
        (ThinProd ε K).Correct x out := by sorry
end OpenProblems.QEDM032
