-- Prove2me | Theorems.hex_5a.hex_fb.Thm_WitnessExpansion_proposition_4
-- name    : WitnessExpansion.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:26.832106+00:00
-- url     : https://prove2.me/theorems/5afb740e-6034-5e12-a509-2286b2d423c4
-- title:
--   Proposition 4 — essential single-witness detection
-- statement:
--   For a probabilistic witness ensemble, $D_{\tilde W_\Omega,\mu,\mathrm{ess}}=\{\rho\mid\mu(\{m\mid\rho\in D_m\})>0\}$, with $D_m=\{\rho\mid\mathrm{Tr}(W_m\rho)<0\}$, satisfies $D_{\mathrm{ess}}\subseteq D_{\tilde W_\Omega,\mu,\infty}$ (A15); if moreover $C_{\tilde W_\Omega,\mu,\infty}=1$, then $D_{\mathrm{ess}}=D_{\tilde W_\Omega,\mu,\infty}$ (A16).
--
--   Differences from the source:
--   - encoding: probabilistic witness ensemble: measurable family of witnesses on a probability space (Ω, μ) → WitnessEnsemble D F (entrywise measurable W, Hermitian, Tr(W_mσ) ≥ 0 on F, detects some state outside F); α ∈ [1,∞] split into real α ≥ 1 and α = ∞ (essSup); reason: same objects; entrywise measurability is measurability of m ↦ W_m
--   - encoding: free set F ⊆ D(H), convex (standing assumption, p. 3) → hypotheses F ⊆ States D, F.Nonempty, Convex ℝ F; reason: a resource theory's free set is a nonempty convex set of states; nonemptiness only excludes the degenerate empty theory, where every sup is vacuous
--   - encoding: detected sets D_∞, D_m, D_ess as sets of density operators → sets of matrices with IsState in each; reason: same sets
-- source:
--   arXiv:2606.27105v1, Proposition 4, p. 22

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 4** (essential single-witness detection), arXiv:2606.27105v1, p. 22. For a
probabilistic witness ensemble, `D_ess ⊆ D_∞` (A15), and if `C_∞ = 1` then `D_ess = D_∞` (A16).
The free set is a nonempty convex set of states (standing assumption, p. 3). -/
theorem proposition_4 {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F) :
    E.essDetected ⊆ E.detectedInf ∧ (E.thresholdInf = 1 → E.essDetected = E.detectedInf) := by sorry

end WitnessExpansion
