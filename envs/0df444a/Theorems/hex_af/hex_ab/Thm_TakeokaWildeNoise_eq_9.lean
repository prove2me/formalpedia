-- Prove2me | Theorems.hex_af.hex_ab.Thm_TakeokaWildeNoise_eq_9
-- name    : TakeokaWildeNoise.eq_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:26.983618+00:00
-- url     : https://prove2.me/theorems/afabf6f1-9356-5c4e-9109-2c47694bb6bc
-- title:
--   Eq. (9) — every generalized divergence is unitarily invariant
-- statement:
--   For every generalized divergence $D$, every unitary $U:\mathcal H\to\mathcal K$ and all states $\rho,\sigma$ on $\mathcal H$,
--   $$D(U\rho U^\dagger\|U\sigma U^\dagger)=D(\rho\|\sigma).$$
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: generalized divergence: a function of two states satisfying (8) for every quantum channel → GeneralizedDivergence: one function div on every ℓ²(I) (I : Type), with div(N(ρ)‖N(σ)) ≤ div(ρ‖σ) for every Channel I J and all states; nothing else assumed; reason: the data-processing requirement of (8) quantifies over channels between any two systems, so D is a family over all systems
--   - generalization: a generalized divergence produces a non-negative real number → values in [0, ∞] (ℝ≥0∞); reason: every real-valued generalized divergence is one; relative entropy and D^ε_H take the value +∞; the statement specializes to real-valued D
--   - generalization: U a unitary operator on one Hilbert space → U an isometric isomorphism ℓ²(I) ≃ ℓ²(J) between possibly different spaces; reason: J = I is the paper's case; the paper's proof (both U(·)U† and U†(·)U are channels) is unchanged
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (9), p. 3

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences

open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01 (boundedConjugation)

namespace TakeokaWildeNoise

/-- Eq. (9) (arXiv:1611.09165v1, p. 3): every generalized divergence is unitarily invariant,
`D(UρU†‖UσU†) = D(ρ‖σ)`, for every unitary (isometric isomorphism) `U : ℓ²(I) → ℓ²(J)` and all
states `ρ, σ`. -/
theorem eq_9 (D : GeneralizedDivergence) {I J : Type} (U : Hilbert I ≃ₗᵢ[ℂ] Hilbert J)
    (ρ σ : State I) :
    D.div (boundedConjugation U.toLinearIsometry.toContinuousLinearMap ρ.coefficients)
        (boundedConjugation U.toLinearIsometry.toContinuousLinearMap σ.coefficients) =
      D.div ρ.coefficients σ.coefficients := by sorry

end TakeokaWildeNoise
