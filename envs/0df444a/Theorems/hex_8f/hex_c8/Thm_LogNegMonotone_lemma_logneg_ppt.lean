-- Prove2me | Theorems.hex_8f.hex_c8.Thm_LogNegMonotone_lemma_logneg_ppt
-- name    : LogNegMonotone.lemma_logneg_ppt
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:08.13508+00:00
-- url     : https://prove2.me/theorems/8fc83490-507d-5dcf-8634-e54df4737dbf
-- title:
--   Lemma (p. 3) — the logarithmic negativity is a full entanglement monotone under trace-preserving CP-PPT operations
-- statement:
--   Let $A,B,A',B'$ be finite-dimensional, and let $(\Psi_i)_{i\in I}$ be a finite family of linear maps from operators on $A\otimes B$ to operators on $A'\otimes B'$. Suppose each $\Psi_i$ and each $\Psi_i^\Gamma=\Gamma\circ\Psi_i\circ\Gamma$ is completely positive ($\Gamma$ the partial transpose on party $A$), and $\sum_i\Psi_i$ is trace preserving. Then for every density matrix $\rho$ on $A\otimes B$, with $p_i=\operatorname{tr}\Psi_i(\rho)$ and $\rho_i=\Psi_i(\rho)/p_i$,
--   $$\sum_{i:\,p_i>0}p_i\,LN(\rho_i)\;\le\;LN(\rho),\qquad LN(\sigma)=\log_2\|\sigma^\Gamma\|_1 .$$
--   This is Eq. (1) for the logarithmic negativity under general trace-preserving CP-PPT operations, with sub-selection. A single deterministic CP-PPT channel is the case $|I|=1$.
--
--   Differences from the source:
--   - reading: 'PPT operations' (p. 1: operations that 'map the set of positive partial transpose states into itself', Ref. [12]) → Rains's class: every Ψ_i completely positive and Γ∘Ψ_i∘Γ completely positive, with Σ_i Ψ_i trace preserving; reason: the proof on p. 3 uses exactly 'CP-PPT maps' Ψ_i with Ψ_i^Γ applied as positive maps through Eq. (7); for the larger class of PPT-preserving operations the negativity can increase (arXiv:1711.03835, Theorem 10; platform Open item Intakethird100.P19.negativity_notMonotone)
--   - encoding: ρ_i = Ψ_i(ρ)/tr Ψ_i(ρ) obtained with probability p_i = tr Ψ_i(ρ) → outcomes with p_i = 0 contribute 0 to the average (instrumentAverage); reason: ρ_i is undefined when p_i = 0; the term p_i·E(ρ_i) is read as 0
--   - encoding: operators on finite-dimensional Hilbert spaces; a family {Ψ_i} → complex matrices over finite index types in a fixed product basis; a finite index type ι; ℂ-linear maps; complete positivity as positivity of id_k ⊗ Ψ for every k ∈ ℕ; reason: the paper works with matrices, traces and finite sums throughout; these are the standard finite-dimensional notions
--   - encoding: LN(ρ) = log ||ρ^Γ||_1 (Eq. (3)) → Real.logb 2 (P07.logNeg); reason: the proof of the Lemma writes log2
-- source:
--   arXiv:quant-ph/0505071v2, Lemma (unnumbered, p. 3)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Papers.Independent.Independent1.P07

/-- arXiv:quant-ph/0505071v2, Lemma (unnumbered, p. 3): the logarithmic negativity is an
entanglement monotone, satisfying Eq. (1), for general trace-preserving completely positive PPT
operations. For every finite family `Ψ_i` of linear maps from operators on `A ⊗ B` to operators
on `A' ⊗ B'` with each `Ψ_i` and each `Γ ∘ Ψ_i ∘ Γ` completely positive and `Σ_i Ψ_i` trace
preserving, and every density matrix `ρ`:
`Σ_{i : p_i > 0} p_i log₂ ‖(Ψ_i(ρ)/p_i)^Γ‖₁ ≤ log₂ ‖ρ^Γ‖₁`, `p_i = tr Ψ_i(ρ)`. -/
theorem lemma_logneg_ppt {A B A' B' ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Fintype ι]
    (Ψ : ι → Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A' × B') (A' × B') ℂ)
    (hΨ : IsCPPTInstrument Ψ) (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) :
    instrumentAverage logNeg (fun i => Ψ i ρ) ≤ logNeg ρ := by sorry

end LogNegMonotone
