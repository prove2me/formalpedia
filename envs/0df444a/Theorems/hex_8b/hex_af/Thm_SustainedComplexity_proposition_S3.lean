-- Prove2me | Theorems.hex_8b.hex_af.Thm_SustainedComplexity_proposition_S3
-- name    : SustainedComplexity.proposition_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:12.077328+00:00
-- url     : https://prove2.me/theorems/8bafa4b6-2846-571c-a3b6-09b52bc727f4
-- title:
--   Proposition S3 — under the k-th no-resonance condition, E_t[|ψ(t)⟩⟨ψ(t)|^{⊗k}] ⪯ ρ_d^{⊗k} Σ_π P_π
-- statement:
--   Let $H$ be an $n$-qubit Hamiltonian satisfying the $k$-th no-resonance condition ($k>0$), with eigenstates $\{|\mu\rangle\}$. For every pure state $|\psi\rangle=\sum_\mu c_\mu|\mu\rangle$, the $k$-th temporal moment of $|\psi(t)\rangle=e^{-iHt}|\psi\rangle$ satisfies $\mathbb E_t[|\psi(t)\rangle\langle\psi(t)|^{\otimes k}]\preceq\rho_d^{\otimes k}\sum_{\pi\in S_k}P_\pi$ (Eq. (68)), $\rho_d=\sum_\mu|c_\mu|^2|\mu\rangle\langle\mu|$.
--
--   Differences from the source:
--   - encoding: H with energy eigenstates {|μ⟩} and energies E_μ → an orthonormal eigenbasis u of H with real eigenvalues E (H is then Hermitian), D^eff and ρ_d taken in that basis; reason: under the no-resonance hypotheses the spectrum is non-degenerate, so the eigenbasis is unique up to phases and D^eff, ρ_d do not depend on the choice
--   - encoding: n qubits → qubits on an arbitrary finite site type S, n = |S|; reason: any n-qubit register is such a type (e.g. Fin n)
--   - reading: E_t[X(t)] = lim_{T→∞} (1/T) ∫₀ᵀ X(t) dt → the entrywise limit exists and equals a matrix M with ρ_d^{⊗k} Σ_π P_π − M positive semidefinite; reason: the paper defines E_t as this limit, so its existence is part of the statement
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Proposition S3, SM p. 13 (PDF 22)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Proposition S3** (bound on temporal moments). arXiv:2609.26885v2, Proposition S3,
SM p. 13 (PDF 22).

Let `H` be a Hamiltonian on `n` qubits with orthonormal eigenbasis `{|μ⟩}` (energies `E_μ`)
satisfying the `k`-th no-resonance condition, `k > 0`, and `|ψ⟩ = ∑_μ c_μ|μ⟩` a pure state. Then the
`k`-th temporal moment `E_t[|ψ(t)⟩⟨ψ(t)|^{⊗k}] = lim_{T→∞} (1/T) ∫₀ᵀ |ψ(t)⟩⟨ψ(t)|^{⊗k} dt` exists
(entrywise) and `E_t[|ψ(t)⟩⟨ψ(t)|^{⊗k}] ⪯ ρ_d^{⊗k} ∑_{π ∈ S_k} P_π` (Eq. (68)), with
`ρ_d = ∑_μ |c_μ|² |μ⟩⟨μ|`. -/
theorem proposition_S3 {S : Type*} [Fintype S] [DecidableEq S] (H : Op S)
    (u : Config S → Config S → ℂ) (E : Config S → ℝ) (hu : IsONEigenbasis H u E) (k : ℕ) (hk : 0 < k)
    (hres : NoResonance k E) (ψ : Vec S) (hψ : IsUnitVec ψ) :
    ∃ M : Matrix (Fin k → Config S) (Fin k → Config S) ℂ,
      (∀ x y, Tendsto (fun T : ℝ =>
          (∫ t in (0 : ℝ)..T, tensorPow (ketbra (evolveVec H t ψ)) k x y) / (T : ℂ))
        atTop (nhds (M x y))) ∧
      (tensorPow (diagState u ψ) k * ∑ π : Equiv.Perm (Fin k), permOp k π - M).PosSemidef := by sorry

end SustainedComplexity
