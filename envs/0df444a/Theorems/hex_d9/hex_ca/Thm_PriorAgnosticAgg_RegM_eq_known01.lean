-- Prove2me | Theorems.hex_d9.hex_ca.Thm_PriorAgnosticAgg_RegM_eq_known01
-- name    : PriorAgnosticAgg.RegM_eq_known01
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:21:35.835361+00:00
-- url     : https://prove2.me/theorems/d9ca93d0-efb3-52ef-96cb-a6cac10c09db
-- title:
--   Known marginals: unknown states do not hurt (general and Blackwell-ordered)
-- statement:
--   Let $g$ be a marginal-aware aggregator: from the two marginal forecast distributions $(P_1,P_2)$ it selects an aggregation function $g(P_1,P_2):[0,1]^2\to[0,1]$, assumed Borel measurable. Then:
--   1. over **general** information structures, its worst-case regret is the same whether the state space is unknown or known to be $\{0,1\}$:
--   $$\sup_{\Theta,\pi}L\big(g(P_1^\pi,P_2^\pi)\mid\Theta,\pi\big)=\sup_{\pi}L\big(g(P_1^\pi,P_2^\pi)\mid\{0,1\},\pi\big);$$
--   2. the same holds over **Blackwell-ordered** information structures.
--
--   Thus, in the known-marginals setting of Section 5, the state space matters only under conditional independence: for general structures the minimax regret is $1/4$ in both settings (Proposition 5.4), and for Blackwell-ordered structures it is $0$ in both (follow the expert whose marginal has the larger second moment).
--
--   **Formalization Note** A marginal-aware aggregator is the mission's `MarginalAgg`, its regret is `regretM`, and `RegM g P` is the supremum in `EReal` over instances satisfying `P`.
-- source:
--   arXiv:2604.24517v2, Section 5 (pp. 19-20), Proposition 5.4 (p. 24), Table 1

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem RegM_eq_known01 (g : MarginalAgg) (hg : IsMarginalAgg g)
    (hgm : ∀ P₁ P₂ : Measure ℝ, Measurable (Function.uncurry (g P₁ P₂))) :
    RegM.{u} g (fun _ => True) = RegM.{u} g (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    RegM.{u} g Instance.IsBlackwellOrdered =
      RegM.{u} g (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
