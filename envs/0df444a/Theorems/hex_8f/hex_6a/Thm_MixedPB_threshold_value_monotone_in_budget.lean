-- Prove2me | Theorems.hex_8f.hex_6a.Thm_MixedPB_threshold_value_monotone_in_budget
-- name    : MixedPB.threshold_value_monotone_in_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:36:30.801536+00:00
-- url     : https://prove2.me/theorems/8f6ace92-0214-5bd9-b30b-a235a706f195
-- title:
--   The Value-Based threshold value is monotone in the MES budget
-- statement:
--   The threshold value of the Value-Based method can only grow when the MES budget grows.
--
--   Let $I$ be a participatory-budgeting instance with positive satisfaction values $\mu$, let $P_0$ be the pre-selected projects, and let $v(q)=|N_q|\mu(q)/c(q)$. Let $B\le B'$ be two MES budgets, and let $v^*$ and $v'^*$ be the threshold values for $B$ and $B'$. Recall that the threshold value is the largest value of an eligible project ($q\notin P_0$ with $c(U(q))+c(q)\le B_{MES}$), or $0$ if there is none. Then
--   $$
--   v^*\le v'^* .
--   $$
--
--   Every project eligible under $B$ remains eligible under $B'$. This is the mechanism behind the ex-ante budget-increase variant in Appendix D: raising the MES budget can raise the threshold value. In the example preceding the failure of the intermediate and ex-post variants, it rises from $v^*=0$ to $v^*=100$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), definition of the Value-Based threshold value v* (Section 5) and Appendix D (ex-ante budget increase recomputes v*; example before Proposition 9); arXiv 2606.23320v2

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem threshold_value_monotone_in_budget {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (pre : Finset P)
    (B B' v v' : ℝ) (hBB' : B ≤ B')
    (hv : IsThresholdValue I μ B pre v) (hv' : IsThresholdValue I μ B' pre v') :
    v ≤ v' := by sorry

end MixedPB
