-- Prove2me | Theorems.hex_c7.hex_57.Thm_BosonicChannelCLT_Main_additive_noise_convolution
-- name    : BosonicChannelCLT.Main.additive_noise_convolution
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:55.029367+00:00
-- url     : https://prove2.me/theorems/c75768c0-abdb-5c2b-b4bc-24908ba58883
-- title:
--   Additive-noise convolution — $\mathcal N_W^{\boxplus n}=\mathcal N_{W^{\boxplus n}}$ (corrected: Eq. (12) exponent)
-- statement:
--   Let $W$ be a $\mathbb C$-valued random variable with law $\mu$, and let $\mathcal N_W(T)=\int D_\omega TD_\omega^\dagger\,d\mu(\omega)$ be the additive-noise channel.
--
--   1. $\mathcal N_W$ is a linear bosonic channel with $L=\mathrm{id}$ and scaling function the symplectic characteristic function of $W$:
--   $$\chi_{\mathcal N_W(T)}(z)=\chi_T(z)\,\chi_W(z),\qquad \chi_W(z)=\mathbb E\big[e^{z\bar W-\bar zW}\big].$$
--   2. For $n\ge1$, $\chi_W(z/\sqrt n)^n$ is the symplectic characteristic function of $W^{\boxplus n}=(W_1+\cdots+W_n)/\sqrt n$, where the $W_i$ are i.i.d. copies of $W$.
--   3. For $n\ge1$ and every trace-class $T$, $\mathcal N_W^{\boxplus n}(T)=\mathcal N_{W^{\boxplus n}}(T)$.
--
--   On additive-noise channels the channel convolution is exactly the classical normalized sum of the noise.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - correction: Eq. (12): χ_W(z) = ∫ p_W(ω) e^{√t(zᵀω̄ − z̄ᵀω)} d²ω → χ_W(z) = E[e^{zW̄ − z̄W}]; reason: the stray √t is a typo: D_ω†D_zD_ω = e^{zω̄ − z̄ω}D_z (Weyl relation) gives χ_{N_W(T)}(z) = χ_T(z)E[e^{zW̄−z̄W}], consistent with Eq. (11) and the classical-CLT discussion
--   - generalization: W with density p_W → W with an arbitrary probability law μ on ℂ; reason: every density defines a law; the statement specializes to it
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Eqs. (11)–(12) and the paragraph after, p. 4

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Additive-noise convolution** (arXiv:2605.16782v1, Eqs. (11)–(12) and the paragraph after,
p. 4). For the law `μ` of a `ℂ`-valued random variable `W`: (i) `N_W` is a linear channel with
`L = id` and scaling function the symplectic characteristic function `χ_W(z) = E[e^{zW̄ − z̄W}]`
(Eq. (12), corrected); (ii) `χ_W(z/√n)ⁿ` is the symplectic characteristic function of
`W^{⊞n} = (W₁ + ⋯ + Wₙ)/√n`; (iii) `N_W^{⊞n} = N_{W^{⊞n}}` for every `n ≥ 1`. -/
theorem additive_noise_convolution (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsLinearChannel (addNoise μ) (noiseChar μ) LinearMap.id ∧
    (∀ n : ℕ, 0 < n → ∀ z : ℂ,
      noiseChar (noiseConv μ n) z = noiseChar μ (z / (Real.sqrt n : ℂ)) ^ n) ∧
    (∀ n : ℕ, 0 < n → ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T →
      symConv (addNoise μ) n T = addNoise (noiseConv μ n) T) := by sorry

end BosonicChannelCLT.Main
