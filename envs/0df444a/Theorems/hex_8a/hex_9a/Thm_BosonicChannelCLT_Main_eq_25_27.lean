-- Prove2me | Theorems.hex_8a.hex_9a.Thm_BosonicChannelCLT_Main_eq_25_27
-- name    : BosonicChannelCLT.Main.eq_25_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:05.05454+00:00
-- url     : https://prove2.me/theorems/8a9a2b44-1796-5ebb-bf8e-47a7c26660d4
-- title:
--   Eqs. (25)–(27) — the convolution on coherent states
-- statement:
--   Let $n\ge1$.
--
--   1. (Eq. (25)) Every $n$-beam splitter unitary maps product coherent states to product coherent states:
--   $$U_n\,|\vec\alpha\rangle\langle\vec\alpha|\,U_n^\dagger=|V_n\vec\alpha\rangle\langle V_n\vec\alpha|,\qquad |\vec\alpha\rangle=|\alpha_1\rangle\otimes\cdots\otimes|\alpha_n\rangle .$$
--   2. (Eq. (26)) For every channel $\mathcal N$ and $\alpha\in\mathbb C$,
--   $$\mathcal N^{\boxplus n}(|\alpha\rangle\langle\alpha|)=\big(\mathcal N(|\alpha/\sqrt n\rangle\langle\alpha/\sqrt n|)\big)^{\boxplus n}.$$
--   3. (Eq. (27)) For every trace-class $\sigma$ and $z\in\mathbb C$, $\chi_{\sigma^{\boxplus n}}(z)=\chi_\sigma(z/\sqrt n)^n$.
--
--   These identities reduce the analysis of $\mathcal N^{\boxplus n}$ on coherent inputs to a product of characteristic functions near the origin.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - reading: U_n(|α₁⟩⊗⋯⊗|αₙ⟩) = |β₁⟩⊗⋯⊗|βₙ⟩, β = V_nα → U|α⃗⟩⟨α⃗|U† = |V_nα⃗⟩⟨V_nα⃗| for every U satisfying (6); reason: Eq. (6) fixes U_n only up to a global phase; the vector identity holds for the phase with U_n|0⟩ = |0⟩, the projector identity for every phase
--   - generalization: Eq. (27) for σ = N(|α/√n⟩⟨α/√n|) → for every trace-class σ; reason: the state of Eq. (27) is trace class
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Eqs. (25)–(27), p. 7

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Eqs. (25)–(27)** (arXiv:2605.16782v1, Eqs. (25)–(27), p. 7). For `n ≥ 1`:
(25) every `n`-beam splitter maps product coherent states to product coherent states,
`U |α⃗⟩⟨α⃗| U† = |V_n α⃗⟩⟨V_n α⃗|`; (26) for every channel `N` and `α ∈ ℂ`,
`N^{⊞n}(|α⟩⟨α|) = (N(|α/√n⟩⟨α/√n|))^{⊞n}`; (27) `χ_{σ^{⊞n}}(z) = χ_σ(z/√n)ⁿ` for every
trace-class `σ`. -/
theorem eq_25_27 (n : ℕ) (hn : 0 < n) :
    (∀ U : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ, IsBeamSplitter n U → ∀ α : Fin n → ℂ,
      mmul (mmul U (cohN α)) U.conjTranspose = cohN ((Vn n).mulVec α)) ∧
    (∀ N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ, IsChannel N → ∀ α : ℂ,
      symConv N n (coh α) = stateConv (N (coh (α / (Real.sqrt n : ℂ)))) n) ∧
    (∀ σ : Matrix ℕ ℕ ℂ, IsTraceClass σ → ∀ z : ℂ,
      chi (stateConv σ n) z = chi σ (z / (Real.sqrt n : ℂ)) ^ n) := by sorry

end BosonicChannelCLT.Main
