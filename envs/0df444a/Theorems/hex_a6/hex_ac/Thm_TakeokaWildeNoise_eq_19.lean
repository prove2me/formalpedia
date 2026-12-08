-- Prove2me | Theorems.hex_a6.hex_ac.Thm_TakeokaWildeNoise_eq_19
-- name    : TakeokaWildeNoise.eq_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:19.785522+00:00
-- url     : https://prove2.me/theorems/a6ac9b0b-1958-599f-8e1e-7784a522459f
-- title:
--   Eq. (19) — Petz and sandwiched Rényi bounds for adaptive channel discrimination
-- statement:
--   For every pair of environment-parametrized channels with environments $\theta_1,\theta_2$ (common unitary), every adaptive strategy with $M\ge1$ calls, and $p_i=p_{\hat X|X}(\cdot|x_i)$:
--   $$D_\alpha(p_1\|p_2)\le M\,D_\alpha(\theta_1\|\theta_2)\quad\text{for every }\alpha\in(0,1)\cup(1,2],$$
--   $$\widetilde D_\alpha(p_1\|p_2)\le M\,\widetilde D_\alpha(\theta_1\|\theta_2)\quad\text{for every }\alpha\in[1/2,1)\cup(1,\infty).$$
--   These are the ranges in which data processing holds.
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: M ≥ 1 calls to the channel → M = n + 1 for n : ℕ (AdaptiveStrategy A B n has n interleaved channels); reason: the same set of M
--   - reading: final measurement {Λ^x̂_{R_M B_M}}_x̂ (outcome set not specified) → a POVM indexed by a countable outcome type: Λ^x̂ ≥ 0, every finite partial sum ≤ I, ∑ Λ^x̂ = I entrywise; reason: the paper writes the measurement as a family {Λ^x̂}_x̂ and sums over x̂; continuous outcome sets are not considered (declared outcome-space convention of the mission)
--   - encoding: D(p_{X̂|X}(x̂|x₁)‖p_{X̂|X}(x̂|x₂)) for two probability distributions → D applied to the classical states ∑_x̂ p(x̂)|x̂⟩⟨x̂| on ℓ²(X̂) (diagState); reason: the standard identification used by the first inequality of (14): the measurement is the channel ρ ↦ ∑ Tr(Λ^x̂ρ)|x̂⟩⟨x̂|
--   - encoding: log without base → natural logarithm; reason: every formula of the paper is base-consistent; V, the fidelity and the QFI conversions use natural log
--   - encoding: α ∈ [0, 1) ∪ (1, 2] for D_α and α ∈ [1/2, 1) ∪ (1, ∞] for D̃_α (the quoted data-processing ranges) → α ∈ (0, 1) ∪ (1, 2] and α ∈ [1/2, 1) ∪ (1, ∞); reason: (17)-(18) define D_α and D̃_α only for α ∈ (0, 1) ∪ (1, ∞); the endpoints α = 0 and α = ∞ have no definition in the paper and are the only excluded cases
--   - encoding: Rényi divergences (17)-(18) on infinite-dimensional states, values unspecified at support failure → petzRenyi via complete eigenbases (Tr ρ^α σ^{1−α} = ∑ λᵢ^α μⱼ^{1−α}|⟨bᵢ,cⱼ⟩|²) and sandwichedRenyi via the spectral calculus, (σ + εI)^{(1−α)/α} with ε ↓ 0 for α > 1; values in [0, ∞]; reason: the standard extensions; they agree with (17)-(18) whenever those are finite expressions
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (19), p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_dc.hex_93.Def_TakeokaWildeNoise_Adaptive

open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

namespace TakeokaWildeNoise

/-- Eq. (19) (arXiv:1611.09165v1, p. 4): for every adaptive strategy with `M = n + 1` calls to the
environment-parametrized channels with environments `θ₁`, `θ₂`, and `pᵢ = p_{X̂|X}(·|xᵢ)`:
`D_α(p₁‖p₂) ≤ M D_α(θ₁‖θ₂)` for every `α ∈ (0, 1) ∪ (1, 2]` (Petz, (17)), and
`D̃_α(p₁‖p₂) ≤ M D̃_α(θ₁‖θ₂)` for every `α ∈ [1/2, 1) ∪ (1, ∞)` (sandwiched, (18)). -/
theorem eq_19 {A B E E' : Type} (U : Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E'))
    (θ₁ θ₂ : State E) (n : ℕ) (S : AdaptiveStrategy A B n) :
    (∀ α : ℝ, (0 < α ∧ α < 1) ∨ (1 < α ∧ α ≤ 2) →
      petzRenyi α (diagState (S.law (envChannel U θ₁.coefficients)))
          (diagState (S.law (envChannel U θ₂.coefficients))) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * petzRenyi α θ₁.coefficients θ₂.coefficients) ∧
    (∀ α : ℝ, (1 / 2 ≤ α ∧ α < 1) ∨ 1 < α →
      sandwichedRenyi α (diagState (S.law (envChannel U θ₁.coefficients)))
          (diagState (S.law (envChannel U θ₂.coefficients))) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * sandwichedRenyi α θ₁.coefficients θ₂.coefficients) := by sorry

end TakeokaWildeNoise
