-- Prove2me | Theorems.hex_55.hex_42.Thm_TakeokaWildeNoise_eq_61
-- name    : TakeokaWildeNoise.eq_61
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:58.364614+00:00
-- url     : https://prove2.me/theorems/55427fbb-fa2e-506d-8171-d2dc730cfe48
-- title:
--   Eq. (61) — the two expressions (21) of the quantum Fisher information agree
-- statement:
--   For every family $x\mapsto\rho_x$ of states, every $x$ and every $q\ge0$,
--   $$\lim_{\delta\to0}\frac{8\big[1-\sqrt{F(\rho_x,\rho_{x+\delta})}\big]}{\delta^2}=q\quad\Longleftrightarrow\quad\lim_{\delta\to0}\frac{-4\log F(\rho_x,\rho_{x+\delta})}{\delta^2}=q,$$
--   with two-sided limits over $\delta\ne0$ and $-\log0=+\infty$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
--   - encoding: log without base → natural logarithm; reason: every formula of the paper is base-consistent; V, the fidelity and the QFI conversions use natural log
--   - generalization: derivation for full-rank, twice-differentiable families (62)-(79), general case cited to [58] → no rank or differentiability hypothesis; reason: the statement (61) itself carries none; the full-rank case is included
--   - encoding: the family {ρ_x}_x and the value I_F → ρ : ℝ → State I and q : ℝ≥0; the second limit is taken in [0, ∞] with −log 0 = +∞; reason: both expressions are ≥ 0; a family defined near x extends to ℝ without changing the limits
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (61), p. 8

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences

open scoped ENNReal Topology
open Filter
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

namespace TakeokaWildeNoise

/-- Eq. (61) (arXiv:1611.09165v1, p. 8; the second equality of (21), p. 4): for every family
`x ↦ ρₓ` of states, every `x` and every `q ≥ 0`,
`lim_{δ→0} 8[1 − √F(ρₓ, ρₓ₊δ)]/δ² = q` if and only if `lim_{δ→0} [−4 log F(ρₓ, ρₓ₊δ)]/δ² = q`
(two-sided limits over `δ ≠ 0`; `−log 0 = +∞`). -/
theorem eq_61 {I : Type} (ρ : ℝ → State I) (x : ℝ) (q : NNReal) :
    Tendsto (fun δ : ℝ =>
        8 * (1 - Real.sqrt (fidelity (ρ x).coefficients (ρ (x + δ)).coefficients)) / δ ^ 2)
      (𝓝[≠] 0) (𝓝 (q : ℝ)) ↔
    Tendsto (fun δ : ℝ =>
        4 * negLogFid (ρ x).coefficients (ρ (x + δ)).coefficients / ENNReal.ofReal (δ ^ 2))
      (𝓝[≠] 0) (𝓝 (q : ℝ≥0∞)) := by sorry

end TakeokaWildeNoise
