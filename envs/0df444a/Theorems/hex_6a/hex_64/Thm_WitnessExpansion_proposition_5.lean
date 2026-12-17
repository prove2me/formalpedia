-- Prove2me | Theorems.hex_6a.hex_64.Thm_WitnessExpansion_proposition_5
-- name    : WitnessExpansion.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:50.842722+00:00
-- url     : https://prove2.me/theorems/6a644dd4-06d4-5937-a560-59d3f28d71b5
-- title:
--   Proposition 5 — the $\alpha=\infty$ WE criterion recovers the single-witness union
-- statement:
--   Let $W$ be a resource witness with standardization $\tilde W$, and $G$ a compact subgroup of free unitaries, with the ensemble $\{U^\dagger\tilde WU\}_{U\in G}$ and the Haar measure. With $D_U=\{\rho\mid\mathrm{Tr}(U^\dagger WU\rho)<0\}$: $\bigcup_{U\in G}D_U\subseteq D_{\tilde W_\Omega,\mu,\infty}$ (A28), and if $C_{\tilde W_\Omega,\mu,\infty}=1$ then $\bigcup_{U\in G}D_U=D_{\tilde W_\Omega,\mu,\infty}$ (A29).
--
--   Differences from the source:
--   - encoding: free set F ⊆ D(H), convex (standing assumption, p. 3) → hypotheses F ⊆ States D, F.Nonempty, Convex ℝ F; reason: a resource theory's free set is a nonempty convex set of states; nonemptiness only excludes the degenerate empty theory, where every sup is vacuous
--   - encoding: G a compact subgroup of U(D) → G : Subgroup (unitaryGroup D ℂ) with IsClosed G; reason: closed subgroups of the compact group U(D) are exactly its compact subgroups
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: D_{W̃_Ω,μ,∞} for the twirled ensemble → {ρ | IsState ρ ∧ weThresholdInf W̃ G F < weNormInf W̃ G ρ}; reason: same set (A5) with L^∞ = essSup under the Haar measure
-- source:
--   arXiv:2606.27105v1, Proposition 5, p. 23

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 5** (recovery of the ordinary single-witness union under twirling),
arXiv:2606.27105v1, p. 23. Let `W` be a resource witness with standardization `W̃`, `G` a compact
subgroup of free unitaries, and `D_U = {ρ | Tr(U†WUρ) < 0}`. For the ensemble `{U†W̃U}_{U∈G}` with
the Haar measure, `⋃_{U∈G} D_U ⊆ D_∞` (A28), and if `C_∞ = 1` then equality holds (A29). -/
theorem proposition_5 {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (hGF : IsFreeUnitaryGroup F G)
    (W : Matrix D D ℂ) (hW : IsResourceWitness F W) :
    let DU : unitaryGroup D ℂ → Set (Matrix D D ℂ) := fun U =>
      {ρ | IsState ρ ∧ (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * ρ).trace.re < 0}
    let DInf : Set (Matrix D D ℂ) :=
      {ρ | IsState ρ ∧ weThresholdInf (standardize W) G F < weNormInf (standardize W) G ρ}
    (⋃ U ∈ G, DU U) ⊆ DInf ∧ (weThresholdInf (standardize W) G F = 1 → (⋃ U ∈ G, DU U) = DInf) := by sorry

end WitnessExpansion
