-- Prove2me | Theorems.hex_af.hex_46.Thm_TargetingNoTransfers_two_point_threshold_optimizer
-- name    : TargetingNoTransfers.two_point_threshold_optimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:27.44748+00:00
-- url     : https://prove2.me/theorems/af46db48-d480-5671-ae09-386e3038a69e
-- title:
--   A two-point optimizer in the threshold representation
-- statement:
--   Under the two-good standing assumptions, if the market-clearing pure option rule is suboptimal, there exist interior thresholds on opposite sides of its cutoff and strictly positive weights for which
--   $$m_a\varphi(a)+m_b\varphi(b)=s.$$
--   The rule $m_ax_a+m_bx_b$ attains maximum welfare. This describes an optimal allocation in terms of the support of its threshold measure.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix D.1, pp. 57–59, (36) and the contact-set argument preceding (37)–(38)

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.two_point_threshold_optimizer (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    ¬ IsOptimal1 P.G P.lam P.s x →
    ∃ a b ma mb : ℝ, 0 < a ∧ b < 1 ∧ a < theta0 q 1 ∧ theta0 q 1 < b ∧ 0 < ma ∧ 0 < mb ∧
      ma • phi2 P a + mb • phi2 P b = P.s ∧
      IsOptimal1 P.G P.lam P.s (fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ) := by sorry
