-- Prove2me | Theorems.hex_a9.hex_8a.Thm_TakeokaWildeNoise_eq_10
-- name    : TakeokaWildeNoise.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:40.909759+00:00
-- url     : https://prove2.me/theorems/a98af32e-022c-5f76-91d1-8061f6656f36
-- title:
--   Eq. (10) — every generalized divergence is invariant under tensoring in the same state
-- statement:
--   For every generalized divergence $D$ and all states $\rho,\sigma$ on $\mathcal H$ and $\tau$ on $\mathcal K$,
--   $$D(\rho\otimes\tau\|\sigma\otimes\tau)=D(\rho\|\sigma).$$
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: generalized divergence: a function of two states satisfying (8) for every quantum channel → GeneralizedDivergence: one function div on every ℓ²(I) (I : Type), with div(N(ρ)‖N(σ)) ≤ div(ρ‖σ) for every Channel I J and all states; nothing else assumed; reason: the data-processing requirement of (8) quantifies over channels between any two systems, so D is a family over all systems
--   - generalization: a generalized divergence produces a non-negative real number → values in [0, ∞] (ℝ≥0∞); reason: every real-valued generalized divergence is one; relative entropy and D^ε_H take the value +∞; the statement specializes to real-valued D
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (10), p. 3

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State productCoeff)

namespace TakeokaWildeNoise

/-- Eq. (10) (arXiv:1611.09165v1, p. 3): every generalized divergence is invariant under tensoring
in the same state, `D(ρ ⊗ τ‖σ ⊗ τ) = D(ρ‖σ)`, for all states `ρ, σ` on `ℓ²(I)` and `τ` on `ℓ²(K)`. -/
theorem eq_10 (D : GeneralizedDivergence) {I K : Type} (ρ σ : State I) (τ : State K) :
    D.div (productCoeff ρ.coefficients τ.coefficients) (productCoeff σ.coefficients τ.coefficients) =
      D.div ρ.coefficients σ.coefficients := by sorry

end TakeokaWildeNoise
