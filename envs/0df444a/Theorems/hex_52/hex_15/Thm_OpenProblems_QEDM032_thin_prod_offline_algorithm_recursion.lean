-- Prove2me | Theorems.hex_52.hex_15.Thm_OpenProblems_QEDM032_thin_prod_offline_algorithm_recursion
-- name    : OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-03T17:55:21.005711+00:00
-- url     : https://prove2.me/theorems/5215c3ce-9065-59d5-aafb-c1cea09398e8
-- title:
--   QED-M032: the $D\ge 2$ case of the offline pruned five-term recursion
-- statement:
--   **The $D\ge 2$ case of the pruned five-term recursion.**
--
--   Let $\varepsilon,c,y,\gamma$ satisfy the hypotheses of `thin_prod_offline_construction`:
--   $\varepsilon>0$, $c>1$, $0<y<1$, $0<\gamma$, $f(y)<0$, $b_c(y)<0$,
--   $\gamma<-\max\{f(y),b_c(y)\}/(2\ln 2)$ and $A(c)+\gamma\ln 2<(\ln 2)/\varepsilon$.
--   Then for every entry-size exponent $K$ there are a deterministic word-RAM program $A$ and a
--   constant $C>0$ such that, on every thin-product instance with $1\le D\le N^\varepsilon$, entries of
--   absolute value at most $N^K$, at most $N^2/\sqrt D$ requested pairs and $2\le D$, and for every
--   admissible word size, $A$ halts within
--   $$
--   \left\lfloor C\cdot \mathrm{offlineCost}(c,y,N,D,|W|)+C\right\rfloor
--   $$
--   steps and outputs the requested entries of $XY$ in the prescribed order.
--
--   The program is the construction of Theorem 5.1 of Tomar, *Which Fine-Grained Lower Bounds Survive
--   the Refutation of 3SUM and APSP?* (Version 4, 27 October 2026, hexagon:2611.00388v1), Section 5,
--   pp. 14--16.  It pads $D$ to $4^m$, computes the $2m+1$ band encodings, and for every tile runs the
--   pruned recursion of Alman and Vassilevska Williams, Section 2.4.2, on the $2L$ levels with the
--   five-term partial-product tensor, returning the product at every visited leaf.  By Majdoddin,
--   arXiv:2610.17420, Theorem 5.1 and Section 6, and Alman--Vassilevska Williams, arXiv:2610.06783,
--   Lemma 10, it computes exactly the requested entries and uses $O(L^2)$ operations per visited leaf.
--   The conjunct `WFProg A.prog` is a harmless normalization of the program's jumps, needed to link it
--   with the $D=1$ routine in the dispatcher.
--
--   This child is strictly weaker than `thin_prod_offline_algorithm`: it restricts the instance class
--   to $D\ge 2$.  It contains the genuinely open algorithmic content of the target; the $D=1$ case is
--   the sibling child `thin_prod_offline_algorithm_d1`.
-- source:
--   Tomar, Which Fine-Grained Lower Bounds Survive the Refutation of 3SUM and APSP?, Version 4, 27 October 2026, hexagon:2611.00388v1, Section 5, proof of Theorem 5.1, pp. 14-16; building on Majdoddin, arXiv:2610.17420, Sections 3-6 and Lemma 6.1, and Alman-Vassilevska Williams, arXiv:2610.06783, Section 2.4.2 and Lemma 10.

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_2d.hex_ce.Def_QED_M032_Linker

namespace OpenProblems.QEDM032
theorem thin_prod_offline_algorithm_recursion (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∀ K : ℕ, ∃ A : WRAlgo, ∃ C : ℝ, 0 < C ∧ WFProg A.prog ∧
      ∀ (x : ThinInst ε K), 2 ≤ x.D → ∀ (w : ℕ),
        WROK A.wc (x.enc) w →
        ∃ out : List ℕ,
          RunsWithin A.prog w (x.enc) (wrBudget C (offlineCost c y x.N x.D x.pairs.length)) out ∧
          (ThinProd ε K).Correct x out := by sorry
