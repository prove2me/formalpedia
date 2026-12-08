-- Prove2me | Theorems.hex_67.hex_af.Thm_SustainedComplexity_lemma_S7
-- name    : SustainedComplexity.lemma_S7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:13.599087+00:00
-- url     : https://prove2.me/theorems/67af63e4-e9fb-5057-a4a1-c18264974dae
-- title:
--   Lemma S7 — Pr_t[D(ψ_A(t), σ) ≤ ε] ≤ exp(−(1−ε)²/(2·2^{(1−γ/2)n−a})) ≤ exp(−exp(γn/8))
-- statement:
--   Let $H$ have spectral ergodicity and $\psi$ be energy dispersed with constant $\gamma>0$. For every subsystem $A$ with $a=|A|>(1-\gamma/8)n$, every state $\sigma$ of $A$ and every $0<\varepsilon<1-\frac1\gamma\exp(7-\gamma n/16)$: if $n\ge\frac{16}\gamma(7+\log\frac1{\gamma(1-\varepsilon)})$, then $\Pr_t[D(\psi_A(t),\sigma)\le\varepsilon]\le\exp\big(-\frac{(1-\varepsilon)^2}{2\times2^{(1-\gamma/2)n-a}}\big)\le\exp(-\exp(\frac\gamma8n))$ (Eq. (140)).
--
--   Differences from the source:
--   - generalization: Pr_t[·] ≤ b, Pr_t the T → ∞ limit of the uniform probability over [0, T] → limsup_{T→∞} of the Lebesgue (outer) measure fraction of [0, T] is ≤ b (TimeFracLimsupLE); reason: the paper asserts the limit exists (quasiperiodicity, Kronecker-Weyl); a bound on the limsup implies the bound on the limit, and needs neither existence nor measurability of the event
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - reading: σ (not quantified in the SM statement) → every state σ of A; reason: main-text Lemma 1: "any state σ supported in A"; the proof is uniform in σ
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S7, SM p. 23 (PDF 32)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S7** (double-exponential temporal delocalization). arXiv:2609.26885v2, Lemma S7,
SM p. 23 (PDF 32).

Let `H` have spectral ergodicity and `ψ` be energy dispersed with constant `γ > 0`. For every
subsystem `A` with `a = |A| > (1 − γ/8)n`, every state `σ` of `A` and every
`0 < ε < 1 − (1/γ) exp(7 − γn/16)`, if `n ≥ (16/γ)(7 + log(1/(γ(1 − ε))))` then
`Pr_t[D(ψ_A(t), σ) ≤ ε] ≤ exp(−(1 − ε)²/(2 × 2^{(1−γ/2)n−a})) ≤ exp(−exp(γn/8))` (Eq. (140)),
with `Pr_t` the long-time fraction (its `limsup`). -/
theorem lemma_S7 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (herg : SpectrallyErgodic E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ) (hγ : 0 < γ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (A : Finset S) (hA : (1 - γ / 8) * (Fintype.card S : ℝ) < (A.card : ℝ))
    (σ : Op A) (hσ : IsDensity σ) (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < 1 - 1 / γ * Real.exp (7 - γ * (Fintype.card S : ℝ) / 16))
    (hn : 16 / γ * (7 + Real.log (1 / (γ * (1 - ε)))) ≤ (Fintype.card S : ℝ)) :
    TimeFracLimsupLE (fun t => traceDist (ptrace A (ketbra (evolveVec H t ψ))) σ ≤ ε)
        (Real.exp (-((1 - ε) ^ 2 /
          (2 * (2 : ℝ) ^ ((1 - γ / 2) * (Fintype.card S : ℝ) - A.card))))) ∧
      Real.exp (-((1 - ε) ^ 2 / (2 * (2 : ℝ) ^ ((1 - γ / 2) * (Fintype.card S : ℝ) - A.card)))) ≤
        Real.exp (-Real.exp (γ / 8 * (Fintype.card S : ℝ))) := by sorry

end SustainedComplexity
