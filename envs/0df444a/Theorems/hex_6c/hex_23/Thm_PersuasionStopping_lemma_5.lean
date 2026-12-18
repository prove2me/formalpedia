-- Prove2me | Theorems.hex_6c.hex_23.Thm_PersuasionStopping_lemma_5
-- name    : PersuasionStopping.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:57.698517+00:00
-- url     : https://prove2.me/theorems/6c23f771-e656-5964-9b3a-38600a58caad
-- title:
--   Lemma 5 — approximation from below by f' with uniformly continuous obedience slack
-- statement:
--   Under Assumption 2, for every $f\in\Delta_{\mu_0}$ and every $\epsilon>0$ there is $f'\in\Delta_{\mu_0}$ such that $t\mapsto G(f')(t)$ is uniformly continuous on $T^\circ$ (i.e. $f'\in\Delta^C_{\mu_0}$), $E_{f'}[V]\ge E_f[V]-\epsilon$, and $G(f')(t)\ge G(f)(t)-\epsilon$ for every $t\in T^\circ$.
--
--   Differences from the source:
--   - reading: "for all ϵ" → ε > 0; reason: ε ≤ 0 is not meant
--   - reading: G(f′)(t) ≥ G(f)(t) − ϵ → for every t ∈ T°; reason: G is defined on T° (p. 29)
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Lemma 5, p. 30

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Lemma 5** (arXiv:2406.12278v4, Lemma 5, p. 30). Given Assumption 2, for all `f ∈ Δ_{μ0}` and all
`ε > 0` there exists `f' ∈ Δ^C_{μ0}` (i.e. `f' ∈ Δ_{μ0}` with `t ↦ G(f')(t)` uniformly continuous on
`T°`, p. 29) such that `E_{f'}[V] ≥ E_f[V] − ε` and `G(f')(t) ≥ G(f)(t) − ε` for every `t ∈ T°`. -/
theorem lemma_5 {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (ε : ℝ) (hε : 0 < ε) :
    ∃ f' : Measure ((Θ → ℝ) × ℝ), M.InDeltaMu0 f' ∧ UniformContinuousOn (M.slack f') M.Tint ∧
      ∫ p, M.V p.1 p.2 ∂f - ε ≤ ∫ p, M.V p.1 p.2 ∂f' ∧
      ∀ t ∈ M.Tint, M.slack f t - ε ≤ M.slack f' t := by sorry

end PersuasionStopping
