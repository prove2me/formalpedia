-- Prove2me | Theorems.hex_bd.hex_dc.Thm_SustainedComplexity_theorem_S2
-- name    : SustainedComplexity.theorem_S2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:35.385743+00:00
-- url     : https://prove2.me/theorems/bddc62c9-370e-5cdd-9840-bb85794835a5
-- title:
--   Theorem S2 — spectral ergodicity and energy dispersion imply Pr_t[C_ε(ψ_A(t)) ≤ e^{γn/8}] ≤ exp(−e^{γn/8})
-- statement:
--   Let $H$ be a Hamiltonian having spectral ergodicity, and $\psi$ be energy dispersed with constant $\gamma>0$ under $H$. Then, for any subsystem $A$ with $|A|>(1-\gamma/8)n$ and any $0<\varepsilon<1-\frac2\gamma\exp(7-\gamma n/16)$, $\Pr_t[C_\varepsilon(\psi_A(t))\le\exp(\frac\gamma8n)]\le\exp(-\exp(\frac\gamma8n))$ (Eq. (129)) for $n\ge n_*:=\frac{16}\gamma(7+\log\frac2{\gamma(1-\varepsilon)})$. $H$ need not be local and $\psi$ need not be a product state.
--
--   Differences from the source:
--   - generalization: Pr_t[·] ≤ b, Pr_t the T → ∞ limit of the uniform probability over [0, T] → limsup_{T→∞} of the Lebesgue (outer) measure fraction of [0, T] is ≤ b (TimeFracLimsupLE); reason: the paper asserts the limit exists (quasiperiodicity, Kronecker-Weyl); a bound on the limsup implies the bound on the limit, and needs neither existence nor measurability of the event
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Theorem S2, SM p. 22 (PDF 31)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Theorem S2** (exponential complexity from spectral ergodicity and energy dispersion).
arXiv:2609.26885v2, Theorem S2, SM p. 22 (PDF 31).

Let `H` be any Hamiltonian on `n` qubits (no locality assumed; orthonormal eigenbasis `{|μ⟩}`)
having spectral ergodicity, and `ψ` any pure state (not necessarily a product state) energy dispersed
with constant `γ > 0`. Then for every subsystem `A` with `|A| > (1 − γ/8)n` and every
`0 < ε < 1 − (2/γ) exp(7 − γn/16)`,
`Pr_t[C_ε(ψ_A(t)) ≤ exp(γn/8)] ≤ exp(−exp(γn/8))` (Eq. (129)) whenever
`n ≥ n_* = (16/γ)(7 + log(2/(γ(1 − ε))))`; `Pr_t` is the long-time fraction (its `limsup`). -/
theorem theorem_S2 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (herg : SpectrallyErgodic E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ) (hγ : 0 < γ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 - 2 / γ * Real.exp (7 - γ * (Fintype.card S : ℝ) / 16))
    (hn : 16 / γ * (7 + Real.log (2 / (γ * (1 - ε)))) ≤ (Fintype.card S : ℝ)) :
    LateTimeComplexityBound H ψ ε γ := by sorry

end SustainedComplexity
