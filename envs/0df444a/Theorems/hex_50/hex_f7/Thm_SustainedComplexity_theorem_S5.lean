-- Prove2me | Theorems.hex_50.hex_f7.Thm_SustainedComplexity_theorem_S5
-- name    : SustainedComplexity.theorem_S5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:44.616695+00:00
-- url     : https://prove2.me/theorems/50f7897e-1156-547c-994a-aa4087d442d6
-- title:
--   Theorem S5 — finite time: Pr_{t∼[0,T]}[C_ε(ψ(t)) ≤ e^{γn/8}] ≤ exp(−e^{γn/8}) for T ≥ (2/∆(k_c)) exp(exp((3 log 2/4)γn))
-- statement:
--   Let $H$ have spectral ergodicity and $\psi$ be energy dispersed with constant $\gamma>0$ under $H$. Let $\Delta(k)$ be the $k$-th spectral gap of $H$, $0<\varepsilon<1$, $k_c=\lceil\exp(\frac{\log2}2\gamma n)\rceil$ and $T\ge\frac2{\Delta(k_c)}\exp(\exp(\frac{3\log2}4\gamma n))$ (Eq. (208)). Then $\Pr_{t\sim[0,T]}[C_\varepsilon(\psi(t))\le\exp(\frac\gamma8n)]\le\exp(-\exp(\frac\gamma8n))$ (Eq. (209)) for $n\ge n_*:=\frac{16}\gamma(7+\log\frac2{\gamma(1-\varepsilon)})$.
--
--   Differences from the source:
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - encoding: Pr_{t∼[0,T]} → Lebesgue (outer) measure of the event within [0, T] divided by T (timeFrac); reason: the uniform probability on [0, T]; outer measure needs no measurability of the event
--   - encoding: ∆(k) = min over multiplicity vectors → sInf over the finite set of values (kGap); reason: the set is finite and nonempty for n ≥ 1, so the infimum is the minimum
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Theorem S5, SM p. 35 (PDF 44)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Theorem S5** (exponential quantum circuit complexity at finite time).
arXiv:2609.26885v2, Theorem S5, SM p. 35 (PDF 44).

Let `H` (orthonormal eigenbasis `{|μ⟩}`, energies `E_μ`) have spectral ergodicity and `ψ` be energy
dispersed with constant `γ > 0`. Let `∆(k)` be the `k`-th spectral gap (Eq. (207)),
`k_c = ⌈exp((log 2/2) γn)⌉`, `0 < ε < 1` and `n ≥ n_* = (16/γ)(7 + log(2/(γ(1 − ε))))`. Then for
every `T ≥ (2/∆(k_c)) exp(exp((3 log 2/4) γn))` (Eq. (208)),
`Pr_{t∼[0,T]}[C_ε(ψ(t)) ≤ exp(γn/8)] ≤ exp(−exp(γn/8))` (Eq. (209)), for the full system. -/
theorem theorem_S5 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (herg : SpectrallyErgodic E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ) (hγ : 0 < γ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hn : 16 / γ * (7 + Real.log (2 / (γ * (1 - ε)))) ≤ (Fintype.card S : ℝ)) (T : ℝ)
    (hT : 2 / kGap E ⌈Real.exp (Real.log 2 / 2 * γ * (Fintype.card S : ℝ))⌉₊ *
        Real.exp (Real.exp (3 * Real.log 2 / 4 * γ * (Fintype.card S : ℝ))) ≤ T) :
    timeFrac (fun t => (robustComplexity ε (ketbra (evolveVec H t ψ)) : ℝ) ≤
        Real.exp (γ / 8 * (Fintype.card S : ℝ))) T ≤
      Real.exp (-Real.exp (γ / 8 * (Fintype.card S : ℝ))) := by sorry

end SustainedComplexity
