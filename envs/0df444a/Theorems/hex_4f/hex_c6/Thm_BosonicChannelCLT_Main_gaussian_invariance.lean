-- Prove2me | Theorems.hex_4f.hex_c6.Thm_BosonicChannelCLT_Main_gaussian_invariance
-- name    : BosonicChannelCLT.Main.gaussian_invariance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:54.052175+00:00
-- url     : https://prove2.me/theorems/4fc6eee9-d4c2-565d-93a4-71b990a7a456
-- title:
--   Gaussian invariance — $\mathcal N_G^{\boxplus n}=\mathcal N_G$ for centered Gaussian channels
-- statement:
--   Let $\mathcal N$ be a centered Gaussian channel. In the paper's characterization this means a linear channel $\mathcal N^\dagger(D_z)=f_G(z)D_{L(z)}$ whose scaling function is the exponential of a homogeneous quadratic polynomial in $(z,\bar z)$,
--   $$f_G(z)=\exp\big(c_1z^2+c_2z\bar z+c_3\bar z^2\big),\qquad c_1,c_2,c_3\in\mathbb C .$$
--   Then $\mathcal N^{\boxplus n}(T)=\mathcal N(T)$ for every $n\ge1$ and every trace-class $T$.
--
--   So the symmetric convolution fixes every centered Gaussian channel, as the classical normalized sum fixes centered Gaussian laws.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - reading: N_G a (centered) Gaussian channel → linear channel whose scaling function is exp(c₁z² + c₂zz̄ + c₃z̄²); reason: the paper's own characterization of centered Gaussian channels, p. 3
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Channel symmetric convolution, p. 3 (first observation and the paragraph after Eq. (9))

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Gaussian invariance** (arXiv:2605.16782v1, Channel symmetric convolution, p. 3). A centered
Gaussian channel, i.e. a linear channel whose scaling function is the exponential of a homogeneous
quadratic polynomial in `(z, z̄)`, is a fixed point of the symmetric convolution:
`N_G^{⊞n} = N_G` for every `n ≥ 1`. -/
theorem gaussian_invariance (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (L : ℂ →ₗ[ℝ] ℂ) (c₁ c₂ c₃ : ℂ)
    (hN : IsLinearChannel N (fun z => Complex.exp (c₁ * z ^ 2 + c₂ * z * conj z + c₃ * conj z ^ 2)) L)
    (n : ℕ) (hn : 0 < n) :
    ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T → symConv N n T = N T := by sorry

end BosonicChannelCLT.Main
