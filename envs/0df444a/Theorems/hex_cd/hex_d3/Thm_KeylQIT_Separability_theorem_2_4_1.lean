-- Prove2me | Theorems.hex_cd.hex_d3.Thm_KeylQIT_Separability_theorem_2_4_1
-- name    : KeylQIT.Separability.theorem_2_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:40.079488+00:00
-- url     : https://prove2.me/theorems/cdd314c5-281f-5525-967e-60d435f60210
-- title:
--   Theorem 2.4.1 — a state is separable iff $(\mathrm{Id}\otimes T^*)\rho\ge0$ for every positive map $T^*:\mathcal B^*(\mathcal K)\to\mathcal B^*(\mathcal H)$
-- statement:
--   Let $H$, $K$ be finite dimensional Hilbert spaces and $\rho$ a state on $H\otimes K$. Then $\rho$ is separable (a finite convex combination of product states, Definition 2.2.5) if and only if for every positive linear map $T^*:\mathcal B^*(K)\to\mathcal B^*(H)$ (Schrödinger picture; positive means positive operators go to positive operators; complete positivity, unitality and trace preservation are not required) the operator $(\mathrm{Id}\otimes T^*)\rho$ on $H\otimes H$ is positive semidefinite. Both directions are stated.
--
--   Differences from the source:
--   - encoding: states and functionals in B*(H ⊗ K) on finite dimensional Hilbert spaces H, K → complex matrices indexed by finite types H × K; a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); reason: finite dimension; B*(H ⊗ K) is identified with operators through ρ(A) = tr(ρA), as on p. 22; same instances
--   - encoding: separable: ρ = Σ_j λ_j ρ_j^(1) ⊗ ρ_j^(2), finitely many terms, states ρ_j^(k), weights λ_j > 0 (Definition 2.2.5) → QAlgorithms.Entanglement.IsSeparableDensity: weights w_j ≥ 0 with Σ_j w_j = 1, density matrices A_j, B_j; reason: zero-weight terms can be dropped and Σ λ_j = tr ρ = 1 for a state, so both define the same set of states
--   - encoding: Hilbert spaces H, K → instance arguments [Nonempty H] [Nonempty K] (required by IsSeparableDensity); reason: a state exists only on a nonzero space; the hypothesis that ρ is a density matrix already excludes empty index types
--   - encoding: positive map T* : B*(K) → B*(H) and (Id ⊗ T*)ρ → a ℂ-linear map T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ with EquivPosMaps.TwoPositive.IsPositiveMap T, and QAlgorithms.idTensorSuperop T ρ (T applied to the second tensor factor); reason: finite dimension: B*(K) is identified with operators on K by the trace; idTensorSuperop is the linear extension of A ⊗ B ↦ A ⊗ T(B)
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 2.4.1, p. 22

import Definitions.hex_e3.hex_b0.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.hex_b6.hex_6a.Def_EquivPosMaps_TwoPositive_Basic

open scoped Matrix ComplexOrder

namespace KeylQIT.Separability

/-- **Theorem 2.4.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 2.4.1, p. 22). A state `ρ` on `H ⊗ K` (finite dimensional) is
separable iff for every positive linear map `T* : B*(K) → B*(H)` (Schrödinger picture, not
necessarily completely positive, unital or trace preserving) the operator `(Id ⊗ T*)ρ` on `H ⊗ H`
is positive.

Separability is the published `QAlgorithms.Entanglement.IsSeparableDensity`: a finite convex
combination `Σ_j λ_j ρ_j^{(1)} ⊗ ρ_j^{(2)}` of products of density matrices (Definition 2.2.5).
Positivity of `T*` is the published `EquivPosMaps.TwoPositive.IsPositiveMap`
(positive semidefinite inputs go to positive semidefinite outputs, Definition 2.3.1). -/
theorem theorem_2_4_1 {H K : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (ρ : Matrix (H × K) (H × K) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.Entanglement.IsSeparableDensity ρ ↔
      ∀ T : Matrix K K ℂ →ₗ[ℂ] Matrix H H ℂ, EquivPosMaps.TwoPositive.IsPositiveMap T →
        (QAlgorithms.idTensorSuperop (R := H) (⇑T) ρ).PosSemidef := by sorry

end KeylQIT.Separability
