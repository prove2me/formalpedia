-- Prove2me | Theorems.hex_55.hex_a6.Thm_ConstructiveBundling_proposition_7
-- name    : ConstructiveBundling.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:01.830835+00:00
-- url     : https://prove2.me/theorems/55a6db6b-b99a-5c8d-851a-b2ceee3815c0
-- title:
--   Proposition 7 — strict quasi-concavity of a $C^1$ function via its derivative
-- statement:
--   Let $z : T \to \mathbb R$ be continuously differentiable, $T = [\underline t, \overline t]$. Then $z$ is strictly quasi-concave on $T$ if and only if there are no $t < t'$ in $T$ with $\operatorname{sign} z'(t) < 0$ and $\operatorname{sign} z'(t') > 0$, and $z'$ is not identically zero on any nondegenerate interval of $T$.
--
--   Differences from the source:
--   - encoding: z′ → derivWithin z T; reason: z is C¹ on the closed interval; one-sided at the endpoints
--   - reading: "any interval of T" → any [c, d] ⊆ T with c < d; reason: a degenerate interval (a point) would make the condition fail at every zero of z′
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 7, p. 22, PDF p. 24

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

namespace ConstructiveBundling

/-- **Proposition 7** (arXiv:2502.07863v4, Proposition 7, p. 22). Consider `z : T → ℝ` continuously
differentiable, `T = [t̲, t̄]`, `t̲ < t̄`. `z` is strictly quasi-concave on `T` if and only if there do not
exist `t, t′ ∈ T` with `t < t′`, `sign[z′(t)] < 0` and `sign[z′(t′)] > 0`, and `z′` is not identically
zero on any (nondegenerate) interval of `T`. The derivative is taken within `T`. -/
theorem proposition_7 (tlo thi : ℝ) (hlt : tlo < thi) (z : ℝ → ℝ)
    (hz : ContDiffOn ℝ 1 z (typeSpace tlo thi)) :
    StrictQuasiconcaveOn (typeSpace tlo thi) z ↔
      (¬ ∃ t ∈ (typeSpace tlo thi), ∃ t' ∈ (typeSpace tlo thi), t < t' ∧
          Real.sign (derivWithin z (typeSpace tlo thi) t) < 0 ∧
          0 < Real.sign (derivWithin z (typeSpace tlo thi) t')) ∧
        ∀ c d : ℝ, c < d → Set.Icc c d ⊆ (typeSpace tlo thi) →
          ¬ ∀ t ∈ Set.Icc c d, derivWithin z (typeSpace tlo thi) t = 0 := by sorry

end ConstructiveBundling
