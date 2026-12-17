-- Prove2me | Theorems.hex_4d.hex_f3.Thm_TargetingNoTransfers_threshold_supply_slopes
-- name    : TargetingNoTransfers.threshold_supply_slopes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:23.951625+00:00
-- url     : https://prove2.me/theorems/4df3f6ae-8d4f-5f39-8a65-327de7c1dc96
-- title:
--   Supply ratios identify the pure-option cutoff
-- statement:
--   In the two-good model with standing assumptions, let $t_0$ denote the indifferent type of a market-clearing pure option rule. The second supply component is positive on the open interval, the ratio $z\mapsto\varphi_1(z)/\varphi_2(z)$ is strictly increasing there, and
--   $$0<t_0<1,\qquad s_1/s_2=\varphi_1(t_0)/\varphi_2(t_0).$$
--
--   This identifies which pairs of thresholds can jointly clear the market with positive weights.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix D.1, p. 59, paragraph following (38)

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.threshold_supply_slopes (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    (∀ z : ℝ, 0 < z → z < 1 → 0 < phi2 P z 1) ∧
    (∀ a b : ℝ, 0 < a → a < b → b < 1 → phi2 P a 0 / phi2 P a 1 < phi2 P b 0 / phi2 P b 1) ∧
    0 < theta0 q 1 ∧ theta0 q 1 < 1 ∧
    P.s 0 / P.s 1 = phi2 P (theta0 q 1) 0 / phi2 P (theta0 q 1) 1 := by sorry
