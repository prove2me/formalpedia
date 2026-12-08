-- Prove2me | Theorems.hex_8e.hex_bf.Thm_SustainedComplexity_proposition_S6
-- name    : SustainedComplexity.proposition_S6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:12.443544+00:00
-- url     : https://prove2.me/theorems/8ebfbd8e-a89d-5743-a164-6331aa2f2d69
-- title:
--   Proposition S6 — Pr_t[S̄(ψ(t)) ≤ āγ log 2/2] ≤ 2^{−γn/8} for partitions with a_max ≤ γn/4
-- statement:
--   Let $H$ have spectral ergodicity and $\psi$ be energy dispersed with constant $\gamma>0$. Let $\{A_m\}_{m=1}^M$ be a partition of the lattice with $M\le n$ and $a_{\max}=\max_m|A_m|\le\gamma n/4$; $\bar a=n/M$, $\bar S(\psi)=\frac1M\sum_mS(\psi_{A_m})$. Then $\Pr_t[\bar S(\psi(t))\le\bar a\gamma\log2/2]\le2^{-\gamma n/8}$ (Eq. (159)) for all $n\ge\frac{16}\gamma(7+\log_2\frac2\gamma)$.
--
--   Differences from the source:
--   - generalization: Pr_t[·] ≤ b, Pr_t the T → ∞ limit of the uniform probability over [0, T] → limsup_{T→∞} of the Lebesgue (outer) measure fraction of [0, T] is ≤ b (TimeFracLimsupLE); reason: the paper asserts the limit exists (quasiperiodicity, Kronecker-Weyl); a bound on the limsup implies the bound on the limit, and needs neither existence nor measurability of the event
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - encoding: a partition {A_m} of the lattice into M regions → M nonempty, pairwise disjoint sets covering the sites; reason: the meaning of a partition into regions
--   - encoding: von Neumann entropy S → the published vnEntropy, natural logarithm; reason: the threshold ā γ log 2/2 is in nats
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Proposition S6, SM p. 26 (PDF 35); partition and S̄, SM p. 25 (PDF 34)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_bb.hex_bd.Def_SustainedComplexity_Thermalization
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Proposition S6** (extensive average entanglement from spectral ergodicity and energy
dispersion). arXiv:2609.26885v2, Proposition S6, SM p. 26 (PDF 35).

Let `H` (orthonormal eigenbasis `{|μ⟩}`) have spectral ergodicity and `ψ` be energy dispersed with
constant `γ > 0`. Let `{A_m}_{m=1}^M` be a partition of the `n` sites into `M ≤ n` regions with
`a_max = max_m |A_m| ≤ γn/4`, `ā = n/M` and `S̄(ψ) = (1/M) ∑_m S(ψ_{A_m})` (von Neumann entropy,
nats). Then `Pr_t[S̄(ψ(t)) ≤ ā γ log 2 / 2] ≤ 2^{−γn/8}` (Eq. (159)) for all
`n ≥ (16/γ)(7 + log₂(2/γ))`; `Pr_t` is the long-time fraction (its `limsup`). -/
theorem proposition_S6 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (herg : SpectrallyErgodic E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ) (hγ : 0 < γ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (M : ℕ) (A : Fin M → Finset S) (hA : IsPartition A) (hM : M ≤ Fintype.card S)
    (hamax : ∀ m, ((A m).card : ℝ) ≤ γ * (Fintype.card S : ℝ) / 4)
    (hn : 16 / γ * (7 + Real.logb 2 (2 / γ)) ≤ (Fintype.card S : ℝ)) :
    TimeFracLimsupLE
      (fun t => avgEntropy A (evolveVec H t ψ) ≤
        (Fintype.card S : ℝ) / M * γ * Real.log 2 / 2)
      ((2 : ℝ) ^ (-(γ * (Fintype.card S : ℝ) / 8))) := by sorry

end SustainedComplexity
