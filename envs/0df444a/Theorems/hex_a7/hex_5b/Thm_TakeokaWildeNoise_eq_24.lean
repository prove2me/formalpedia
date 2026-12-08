-- Prove2me | Theorems.hex_a7.hex_5b.Thm_TakeokaWildeNoise_eq_24
-- name    : TakeokaWildeNoise.eq_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:20.872552+00:00
-- url     : https://prove2.me/theorems/a75bb32b-8fec-5fac-8c27-0e3387650dd5
-- title:
--   Eq. (24) — Fisher-information bound for adaptive estimation of environment-parametrized channels
-- statement:
--   Let $x\mapsto\theta_x$ be a family of environment states and $\mathcal N^x(L)=\operatorname{Tr}_{E'}\{U(L\otimes\theta_x)U^\dagger\}$. Fix an adaptive strategy with $M\ge1$ calls and a parameter value $x$. Suppose the quantum Fisher information $I_F(x;\{\theta_x\})$ of (21) exists and equals $I_\theta$. Suppose also that the Fisher information $I^{(M)}_F(x;\{\mathcal N^x\})$ of the output laws (1) exists and equals $I_{\rm out}$; it is the same limit (21), taken for the classical states of the laws. Then:
--
--   1. $I_{\rm out}\le M\,I_\theta$;
--   2. every estimator whose variance $v$ obeys the Cramér–Rao bound (23), $v\ge[I^{(M)}_F]^{-1}$, satisfies
--   $$v\ge\big[M\,I_F(x;\{\theta_x\})\big]^{-1}.$$
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: M ≥ 1 calls to the channel → M = n + 1 for n : ℕ (AdaptiveStrategy A B n has n interleaved channels); reason: the same set of M
--   - reading: final measurement {Λ^x̂_{R_M B_M}}_x̂ (outcome set not specified) → a POVM indexed by a countable outcome type: Λ^x̂ ≥ 0, every finite partial sum ≤ I, ∑ Λ^x̂ = I entrywise; reason: the paper writes the measurement as a family {Λ^x̂}_x̂ and sums over x̂; continuous outcome sets are not considered (declared outcome-space convention of the mission)
--   - encoding: D(p_{X̂|X}(x̂|x₁)‖p_{X̂|X}(x̂|x₂)) for two probability distributions → D applied to the classical states ∑_x̂ p(x̂)|x̂⟩⟨x̂| on ℓ²(X̂) (diagState); reason: the standard identification used by the first inequality of (14): the measurement is the channel ρ ↦ ∑ Tr(Λ^x̂ρ)|x̂⟩⟨x̂|
--   - encoding: I_F(x; {σ_x}) ≡ lim_{δ→0} 8[1 − √F(σ_x, σ_{x+δ})]/δ² (21) → HasQFI ρ x q: Tendsto (δ ↦ 8(1 − √F(ρ x, ρ (x+δ)))/δ²) (𝓝[≠] 0) (𝓝 q); existence and value stated together; reason: two-sided limit over δ ≠ 0, as written in (21); no junk limit value is used
--   - reading: Var(x̂ − x) ≥ [I^{(M)}_F]^{-1} (23), quoted Cramér–Rao bound for unbiased estimators [42-45] with unstated regularity → an explicit hypothesis 1 ≤ v · I_out on the variance v; reason: the paper's own step is (20) + (21) ⇒ I^{(M)}_F ≤ M I_F(θ); (23) is quoted, so it enters as an assumption; the form 1 ≤ v·I_out is v ≥ 1/I_out without division by zero
--   - reading: I_F(x; {θ^x_E}) and I^{(M)}_F (the limits (21) taken to exist) → existence and values as hypotheses HasQFI; reason: the paper uses both quantities as defined by (21); the Fisher information of the output law is (21) with the classical fidelity of the laws
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (24), p. 5

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_dc.hex_93.Def_TakeokaWildeNoise_Adaptive

open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

namespace TakeokaWildeNoise

/-- Eq. (24) (arXiv:1611.09165v1, p. 5): let `x ↦ θₓ` be a family of environment states and
`Nˣ(L) = Tr_{E'}{U(L ⊗ θₓ)U†}` the environment-parametrized channels. For every adaptive strategy
with `M = n + 1` calls: if the quantum Fisher information `I_F(x; {θₓ})` of (21) exists and equals
`Iθ`, and the Fisher information `I_F^{(M)}(x; {Nˣ})` of the output laws (1) (the same limit (21)
for the classical states of the laws) exists and equals `Iout`, then `Iout ≤ M Iθ`; hence every
estimator whose variance `v` obeys the Cramér–Rao bound (23), `v ≥ [I_F^{(M)}(x; {Nˣ})]⁻¹`, satisfies
`v ≥ [M I_F(x; {θₓ})]⁻¹`. -/
theorem eq_24 {A B E E' : Type} (U : Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E'))
    (θ : ℝ → State E) (n : ℕ) (S : AdaptiveStrategy A B n) (x Iθ Iout : ℝ)
    (hθ : HasQFI (fun y => (θ y).coefficients) x Iθ)
    (hout : HasQFI (fun y => diagState (S.law (envChannel U (θ y).coefficients))) x Iout) :
    Iout ≤ ((n + 1 : ℕ) : ℝ) * Iθ ∧
      ∀ v : ℝ, 1 ≤ v * Iout → (((n + 1 : ℕ) : ℝ) * Iθ)⁻¹ ≤ v := by sorry

end TakeokaWildeNoise
