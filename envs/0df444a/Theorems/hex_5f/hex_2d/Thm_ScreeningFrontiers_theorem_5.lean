-- Prove2me | Theorems.hex_5f.hex_2d.Thm_ScreeningFrontiers_theorem_5
-- name    : ScreeningFrontiers.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:49.033762+00:00
-- url     : https://prove2.me/theorems/5f2de2f7-41bd-5112-9431-cb4f2aaa820c
-- title:
--   Theorem 5 (Downward Sufficiency) — downward IC and IR mechanisms are weakly improved by IC and IR ones
-- statement:
--   Let $A,T\subseteq\mathbb R$ be compact and $v$ continuous on $A\times T$, nondecreasing in $t$, with strict increasing differences. For every type distribution on $T$ and every redistributive welfare weight $\lambda$, every measurable mechanism $(a,p):T\to A\times\mathbb R$ satisfying all downward IC and all IR constraints is weakly improved (in the objective) by a measurable mechanism $(\tilde a,\tilde p):T\to A\times\mathbb R$ satisfying all IC and IR constraints.
--
--   Differences from the source:
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: any type distribution; redistributive welfare weights → a probability measure on ℝ concentrated on T; λ continuous, nonnegative and nonincreasing on T with E[λ] ≤ 1; reason: the main model's definitions restricted to T (p. 11)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 5, p. 25

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 5 (Downward Sufficiency)** (arXiv:2602.20087v2, Theorem 5, p. 25). Let `A` and `T` be
compact subsets of `ℝ`, and suppose `v(a,t)` is nondecreasing in `t`, and is continuous and has
strict increasing differences on `A × T`. Then, for any type distribution and any redistributive
welfare weights, any mechanism `(a,p) : T → A × ℝ` satisfying the downward IC and IR constraints
can be weakly improved upon by a mechanism `(ã,p̃) : T → A × ℝ` that satisfies all IC and IR
constraints. -/
theorem theorem_5 (A T : Set ℝ) (hA : IsCompact A) (hT : IsCompact T) (v : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ T))
    (hmono : ∀ a ∈ A, MonotoneOn (v a) T)
    (hsid : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v a' t - v a t < v a' t' - v a t')
    (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (m : Mech ℝ) (hreg : Regular v μ m) (hran : RangeIn T A m)
    (hdic : DownwardIC v T m) (hir : IR v T m) :
    ∃ m' : Mech ℝ, Feasible v T A μ m' ∧ objective v μ lam m ≤ objective v μ lam m' := by sorry

end ScreeningFrontiers
