-- Prove2me | Theorems.hex_c8.hex_96.Thm_PlanckThermal_eq_D4
-- name    : PlanckThermal.eq_D4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:50.191913+00:00
-- url     : https://prove2.me/theorems/c896852f-b4c0-5d18-892a-504d03452f1a
-- title:
--   Eq. (D.4) — diagonal bound $\tilde\chi(\rho)\ge\sqrt{p^*(1-p^*)}$
-- statement:
--   Let $\rho=\sum_ip_i|i\rangle\langle i|$ be a full-rank density matrix (any eigen-decomposition) and $I$ any set of indices, with coarse-grained probability $p^*=\sum_{i\in I}p_i$. Then
--
--   $$
--   \tilde\chi(\rho)\ge\tilde\chi(\rho)_{\rm clas}=\sqrt{p^*(1-p^*)}.
--   $$
--
--   The best such bound uses the coarse graining closest to $\{1/2,1/2\}$; for sufficiently mixed thermal states it gives $\tilde\chi\approx1/2$, i.e. $\tau\gtrsim\tau_{\rm Pl}/2$.
--
--   Differences from the source:
--   - encoding: $\rho=e^{-X}/\mathrm{Tr}\,e^{-X}$ (D.1) → positive definite density matrix $\rho$, $X=-\ln\rho$; reason: a state has the exponential form exactly when it is full rank
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (D.4), p. SM 7 (PDF p. 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (D.4)** (diagonal bound, p. SM 7). For a full-rank density matrix
`ρ = Σᵢ pᵢ |i⟩⟨i|` (any eigen-decomposition) and any coarse graining of its populations into a set
`I` of total probability `p* = Σ_{i ∈ I} pᵢ` and its complement: `χ̃(ρ) ≥ √(p*(1 − p*))`. -/
theorem eq_D4 {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) (hρ : IsDensity ρ)
    (hpos : ρ.PosDef) (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (p : d → ℝ)
    (hdiag : ρ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) (I : Finset d) :
    Real.sqrt ((∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i)) ≤ chiTildeRho ρ := by sorry

end PlanckThermal
