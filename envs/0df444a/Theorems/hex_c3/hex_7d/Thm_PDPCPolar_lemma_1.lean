-- Prove2me | Theorems.hex_c3.hex_7d.Thm_PDPCPolar_lemma_1
-- name    : PDPCPolar.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:35.025576+00:00
-- url     : https://prove2.me/theorems/c37d778c-efdd-5dc8-89cd-9b14109d5f7f
-- title:
--   Lemma 1 (coherent gentle measurement): $\langle\Psi^\prime|\Psi\rangle\ge1-\epsilon$
-- statement:
--   Let $\{p_j,\phi_B(j)\}_{j\in J}$ be an ensemble of states with purifications $|\phi(j)\rangle_{BE}$ ($\phi_B(j)=\operatorname{Tr}_E|\phi(j)\rangle\langle\phi(j)|$), and $\{\Lambda_B(j)\}_{j\in J}$ a POVM with $\sum_jp_j\operatorname{Tr}[\Lambda_B(j)\phi_B(j)]\ge1-\epsilon$ (1). For the coherent implementation $V:|\psi\rangle_{BE}\mapsto\sum_j\sqrt{\Lambda_B(j)}|\psi\rangle_{BE}|j\rangle_{A'}$ (2) define
--   $$|\Psi\rangle_{AA'BE}=\sum_j\sqrt{p_j}|j\rangle_AV|\phi(j)\rangle_{BE},\qquad|\Psi'\rangle_{AA'BE}=\sum_j\sqrt{p_j}|j\rangle_A|\phi(j)\rangle_{BE}|j\rangle_{A'}.$$
--   Then $\langle\Psi'|\Psi\rangle\ge1-\epsilon$: the inner product is a real number and it is at least $1-\epsilon$.
--
--   Differences from the source:
--   - reading: ⟨Ψ′|Ψ⟩ ≥ 1 − ϵ → Im ⟨Ψ′|Ψ⟩ = 0 ∧ 1 − ϵ ≤ Re ⟨Ψ′|Ψ⟩; reason: an inequality between a complex number and a real number asserts that the number is real; the proof (5) shows ⟨Ψ′|Ψ⟩ = Σ_j p_j ⟨ϕ(j)|√Λ(j)|ϕ(j)⟩, which is real
--   - encoding: index set {1, …, n} → a finite type J; reason: Lean convention; same instances (J = Fin n)
--   - reading: systems B, E (and the ensemble's B, E) of unstated dimension → finite-dimensional systems, given by finite index types with vectors as functions to ℂ and operators as matrices; reason: the paper never states the dimension of B or E, but Secs. 2.1–3 work with finite-dimensional systems throughout (qudits ℂ^d, traces, POVMs, entropies), every application is a PDPC with B, E ≅ ℂ^d, and the bosonic modes of Sec. 2.5 enter only through Lemma 3 after truncation to Fock levels < d
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Lemma 1, p. 4

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Lemma 1 (coherent gentle measurement), p. 4.
Let `{p_j, ϕ_B(j)}` be an ensemble with purifications `|ϕ(j)⟩_BE` (`ϕ_B(j) = Tr_E |ϕ(j)⟩⟨ϕ(j)|`)
and `{Λ_B(j)}` a POVM with `∑_j p_j Tr[Λ_B(j) ϕ_B(j)] ≥ 1 − ϵ` (1). With the coherent
implementation `V : |ψ⟩_BE ↦ ∑_j √Λ_B(j) |ψ⟩_BE |j⟩_{A′}` (2), the states
`|Ψ⟩_{AA′BE} = ∑_j √p_j |j⟩_A V|ϕ(j)⟩_BE` (3) and `|Ψ′⟩_{AA′BE} = ∑_j √p_j |j⟩_A |ϕ(j)⟩_BE |j⟩_{A′}` (4)
satisfy `⟨Ψ′|Ψ⟩ ≥ 1 − ϵ`: the inner product is real and at least `1 − ϵ`. -/
theorem lemma_1 {J β E : Type} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]
    [Fintype E] [DecidableEq E] (p : J → ℝ) (hp : IsProbVec p) (ϕ : J → β × E → ℂ)
    (hϕ : ∀ j, IsUnitVec (ϕ j)) (Λ : J → Matrix β β ℂ) (hΛ : IsPOVM Λ) (eps : ℝ)
    (h1 : 1 - eps ≤
      ∑ j, p j * ((Λ j * ZeroCapacityChannels.ptraceRight (pureDens (ϕ j))).trace).re) :
    let Ψ : J × J × β × E → ℂ := fun x =>
      (Real.sqrt (p x.1) : ℂ) * ∑ b' : β, msqrt (Λ x.2.1) x.2.2.1 b' * ϕ x.1 (b', x.2.2.2)
    let Ψ' : J × J × β × E → ℂ := fun x =>
      if x.2.1 = x.1 then (Real.sqrt (p x.1) : ℂ) * ϕ x.1 x.2.2 else 0
    (braket Ψ' Ψ).im = 0 ∧ 1 - eps ≤ (braket Ψ' Ψ).re := by sorry

end PDPCPolar
