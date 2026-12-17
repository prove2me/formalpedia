-- Prove2me | Theorems.hex_cf.hex_a7.Thm_TargetingNoTransfers_threshold_welfare_accounts
-- name    : TargetingNoTransfers.threshold_welfare_accounts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:59:23.963232+00:00
-- url     : https://prove2.me/theorems/cfa7e588-9c34-50c1-aa5a-a6b55bc9055c
-- title:
--   Welfare and supplies of market-clearing threshold mixtures
-- statement:
--   For a market-clearing pure option rule at cutoff $t_0$, welfare equals $s_1 w(t_0)/\varphi_1(t_0)$. For two interior cutoffs $a<b$ with positive weights satisfying (7), the allocation $y=m_a x_a+m_b x_b$ is feasible and satisfies
--   $$W(y)=m_aw(a)+m_bw(b),\qquad \int y\,dG=s.$$
--
--   These identities express welfare comparisons in terms of threshold cutoffs alone.
-- source:
--   F. Tokarski, Targeting Without Transfers, https://arxiv.org/pdf/2602.00487v7, Appendix D.1, pp. 57–59, equations (36)–(38)

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
open MeasureTheory TargetingNoTransfers

theorem TargetingNoTransfers.threshold_welfare_accounts (P : Primitives 2) (hP : P.Standing) (q : Pt 2) (x : Pt 2 → Pt 2)
    (hx : IsPureOptionMech P.G P.s q x) :
    objective1 P.G P.lam x = P.s 0 / phi2 P (theta0 q 1) 0 * w2 P (theta0 q 1) ∧
    ∀ a b ma mb : ℝ, 0 < a → a < b → b < 1 → 0 < ma → 0 < mb →
      ma • phi2 P a + mb • phi2 P b = P.s →
      let y := fun θ => ma • thresholdRule a θ + mb • thresholdRule b θ
      IsFeasible1 P.G P.s y ∧ objective1 P.G P.lam y = ma*w2 P a + mb*w2 P b ∧
      ∀ i, ∫ θ, y θ i ∂P.G = P.s i := by sorry
