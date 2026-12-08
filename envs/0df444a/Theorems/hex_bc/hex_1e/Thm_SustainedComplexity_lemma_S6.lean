-- Prove2me | Theorems.hex_bc.hex_1e.Thm_SustainedComplexity_lemma_S6
-- name    : SustainedComplexity.lemma_S6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:13.393234+00:00
-- url     : https://prove2.me/theorems/bc1ef3fc-ee98-5355-8ffa-9d0ed3176765
-- title:
--   Lemma S6 — E_t[F(ψ_A(t), σ)^k] ≤ 2^{k((1−γ/2)n−a)} (2^{n−a}+k−1)!/(2^{n−a}−1)!
-- statement:
--   Let $H$ have spectral ergodicity and $\psi$ be energy dispersed with constant $\gamma$. For every subsystem $A$ with $a$ qubits, every state $\sigma$ of $A$ and every integer $k>0$: $\mathbb E_t[F(\psi_A(t),\sigma)^k]\le2^{k((1-\gamma/2)n-a)}\frac{(2^{n-a}+k-1)!}{(2^{n-a}-1)!}$ (Eq. (122)). Here $F(\rho,\sigma)=(\operatorname{tr}\sqrt{\sqrt\rho\,\sigma\sqrt\rho})^2$ is the squared fidelity of SM p. 2, the published definition `ProdMixedTomo.fidelity`.
--
--   Differences from the source:
--   - generalization: E_t[f] ≤ b, E_t the T → ∞ limit of (1/T)∫₀ᵀ f → limsup_{T→∞} (1/T)∫₀ᵀ f ≤ b (TimeAvgLimsupLE); reason: implies the bound on the limit whenever it exists, as the paper asserts
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S6, SM p. 20 (PDF 29)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_34.hex_3d.Def_ProdMixedTomo_Fidelity
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S6.** arXiv:2609.26885v2, Lemma S6, SM p. 20 (PDF 29).

Let `H` (orthonormal eigenbasis `{|μ⟩}`, energies `E_μ`) have spectral ergodicity and `ψ` be energy
dispersed with constant `γ` (`D^eff_ψ ≥ 2^{γn}`). Then for every subsystem `A` with `a` qubits,
every state `σ` of `A` and every integer `k > 0`,
`E_t[F(ψ_A(t), σ)^k] ≤ 2^{k((1−γ/2)n − a)} (2^{n−a} + k − 1)! / (2^{n−a} − 1)!` (Eq. (122)),
with `E_t` the long-time average (its `limsup`). The fidelity is the published
`ProdMixedTomo.fidelity ρ σ = (tr √(√ρ σ √ρ))²`, the paper's `F(ρ, σ)` (SM p. 2). -/
theorem lemma_S6 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (herg : SpectrallyErgodic E)
    (ψ : Vec S) (hψ : IsUnitVec ψ) (γ : ℝ)
    (hdisp : (2 : ℝ) ^ (γ * (Fintype.card S : ℝ)) ≤ effDim u ψ)
    (A : Finset S) (σ : Op A) (hσ : IsDensity σ) (k : ℕ) (hk : 0 < k) :
    TimeAvgLimsupLE (fun t => ProdMixedTomo.fidelity (ptrace A (ketbra (evolveVec H t ψ))) σ ^ k)
      ((2 : ℝ) ^ ((k : ℝ) * ((1 - γ / 2) * (Fintype.card S : ℝ) - A.card)) *
        ((2 ^ (Fintype.card S - A.card) + k - 1).factorial : ℝ) /
        ((2 ^ (Fintype.card S - A.card) - 1).factorial : ℝ)) := by sorry

end SustainedComplexity
