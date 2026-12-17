-- Prove2me | Theorems.hex_cb.hex_c6.Thm_WitnessExpansion_proposition_3
-- name    : WitnessExpansion.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:12.660599+00:00
-- url     : https://prove2.me/theorems/cbc6bdfb-0204-56f6-9b38-b0cfe36a5875
-- title:
--   Proposition 3 — basic properties of the probabilistic witness ensemble
-- statement:
--   For a probabilistic witness ensemble $\{\tilde W_m\}_{m\in\Omega}$ with probability measure $\mu$ and free set $F$: (1) for every $\alpha\in[1,\infty]$, $D_{\tilde W_\Omega,\mu,\alpha}\cap F=\emptyset$ and $0\le C_{\tilde W_\Omega,\mu,\alpha}\le1$ (A6); (2) for every state $\rho$, $\alpha\mapsto\|f_\rho\|_{L^\alpha(\mu)}$ is nondecreasing on $[1,\infty)$ and converges to $\|f_\rho\|_{L^\infty(\mu)}$ as $\alpha\to\infty$ (A7); (3) $\alpha\mapsto C_{\tilde W_\Omega,\mu,\alpha}$ is nondecreasing and converges to $C_{\tilde W_\Omega,\mu,\infty}$ (A8).
--
--   Differences from the source:
--   - encoding: probabilistic witness ensemble: measurable family of witnesses on a probability space (Ω, μ) → WitnessEnsemble D F (entrywise measurable W, Hermitian, Tr(W_mσ) ≥ 0 on F, detects some state outside F); α ∈ [1,∞] split into real α ≥ 1 and α = ∞ (essSup); reason: same objects; entrywise measurability is measurability of m ↦ W_m
--   - encoding: free set F ⊆ D(H), convex (standing assumption, p. 3) → hypotheses F ⊆ States D, F.Nonempty, Convex ℝ F; reason: a resource theory's free set is a nonempty convex set of states; nonemptiness only excludes the degenerate empty theory, where every sup is vacuous
--   - encoding: ↑ (monotone convergence) in (A7), (A8) → MonotoneOn on [1,∞) together with Tendsto atTop; reason: this is the meaning of ↑
-- source:
--   arXiv:2606.27105v1, Proposition 3, p. 21

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 3** (basic properties of the probabilistic witness ensemble), arXiv:2606.27105v1,
p. 21. For a probabilistic witness ensemble `{W̃_m}` with probability measure `μ`:
(1) for every `α ∈ [1, ∞]`, `D_α ∩ F = ∅` and `0 ≤ C_α ≤ 1` (A6);
(2) for every state `ρ`, `α ↦ ‖f_ρ‖_{L^α(μ)}` is nondecreasing on `[1, ∞)` and tends to
`‖f_ρ‖_{L^∞(μ)}` (A7);
(3) `α ↦ C_α` is nondecreasing on `[1, ∞)` and tends to `C_∞` (A8).
The free set is a nonempty convex set of states (standing assumption, p. 3). -/
theorem proposition_3 {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F) :
    (∀ α : ℝ, 1 ≤ α → E.detected α ∩ F = ∅ ∧ 0 ≤ E.threshold α ∧ E.threshold α ≤ 1) ∧
    (E.detectedInf ∩ F = ∅ ∧ 0 ≤ E.thresholdInf ∧ E.thresholdInf ≤ 1) ∧
    (∀ ρ : Matrix D D ℂ, IsState ρ →
      MonotoneOn (fun α => E.lpNorm α ρ) (Set.Ici 1) ∧
      Tendsto (fun α => E.lpNorm α ρ) atTop (𝓝 (E.linfNorm ρ))) ∧
    (MonotoneOn E.threshold (Set.Ici 1) ∧ Tendsto E.threshold atTop (𝓝 E.thresholdInf)) := by sorry

end WitnessExpansion
