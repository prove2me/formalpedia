-- Prove2me | Theorems.hex_d7.hex_32.Thm_PDPCPolar_theorem_1
-- name    : PDPCPolar.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:32.311358+00:00
-- url     : https://prove2.me/theorems/d7320895-838a-514d-b22b-0ac5b47aef5d
-- title:
--   Theorem 1: $F(\Phi_{\bar A\bar R},\Psi_{\bar A\bar R})\ge1-(\sqrt{\epsilon_X}+\sqrt{\epsilon_Z})^2$ for the two-POVM decoder of any EACSS code
-- statement:
--   Let $d$ be prime, $C=(k,\ell,s_x,s_z,H)$ an $m$-qudit EACSS code with $H$ invertible, $|\sigma\rangle_{ABE}$ a purification of a state $\sigma_{AB}$ ($A=\mathbb C^d$, $B,E$ finite-dimensional), $\{\Lambda_{B^m}(z^m;y)\}_{z^m}$ POVMs ($y\in\mathbb F_d^{s_z+\ell}$) with
--   $$\sum_{z^m}\operatorname{Tr}\big[(|z^m\rangle\langle z^m|\otimes\Lambda_{B^m}(z^m,H_Zz^m))\sigma^{\otimes m}_{AB}\big]\ge1-\epsilon_Z\quad(18)$$
--   and $\{\Gamma'_{A'^mB^m}(x^m;y)\}_{x^m}$ POVMs ($y\in\mathbb F_d^{s_x+\ell}$) with
--   $$\sum_{x^m}d^{-m}\operatorname{Tr}\big[\Gamma'(x^m;G_Xx^m)Z^{-x^m}_{A'^m}\sigma^{\otimes m}_{A'B}Z^{x^m}_{A'^m}\big]\ge1-\epsilon_X.\quad(19)$$
--   Let $|\Psi\rangle=WU_\Gamma U_\Lambda V|\sigma\rangle^{\otimes m}|0\rangle_{A'^m}|0\rangle_{\bar R}$ be the output of the scheme of Sec. 3.1. Then the fidelity of $\Psi_{\bar A\bar R}$ with the maximally entangled state $|\Phi\rangle_{\bar A\bar R}$ of $k$ qudit pairs satisfies
--   $$F(\Phi_{\bar A\bar R},\Psi_{\bar A\bar R})\ge1-(\sqrt{\epsilon_X}+\sqrt{\epsilon_Z})^2,$$
--   with $F$ the root fidelity.
--
--   Differences from the source:
--   - reading: "for any σ_AB and choice of orthonormal basis {|k⟩_A}" → the computational basis of A = ℂ^{F_d}, every σ (given by a purification |σ⟩_ABE with finite B, E); reason: a change of basis is a unitary on A that can be absorbed into σ; (18), (19) and the circuit are written in the chosen basis, so quantifying over all σ covers every basis; the scheme leaves E untouched, so Ψ_{ĀR̄} depends only on σ_AB
--   - generalization: registers in contiguous order (first k outputs of V are Ā, next s_z Ǎ, next s_x Â, last ℓ A̲) → any assignment of the m outputs of V to the four registers (EACSSCode.reg); reason: the paper notes (p. 12) that a permutation of the outputs of V puts any register assignment into code order without changing the code; the contiguous assignment is one instance, so the statement specializes to the printed one
--   - reading: W is "the final controlled-Z̄ and F† on each qudit in Ā"; U_Γ "a coherent implementation of Γ" → W = (V on A′^m, controlled phase ω^{r·a′_Ā} from R̄ to Ā′, F† on Ā); U_Γ = Σ_r √Γ(r; ·) ⊗ |r⟩ controlled on the standard basis of Â ∪ A̲ between F† and F (Figure 1); reason: the proof of Theorem 1 (p. 8) realizes the controlled-Z̄ exactly this way and needs W|ψ″₃⟩ = |Φ⟩ ⊗ |ξ⟩; U_Λ is the paper's (22) and U_Γ is the same coherent implementation for Γ
--   - encoding: POVMs Λ, Γ′ and the coherent implementations (22) → POVM families with √Λ, √Γ by the functional calculus; reason: Lean convention; same operators
--   - reading: systems B, E (and the ensemble's B, E) of unstated dimension → finite-dimensional systems, given by finite index types with vectors as functions to ℂ and operators as matrices; reason: the paper never states the dimension of B or E, but Secs. 2.1–3 work with finite-dimensional systems throughout (qudits ℂ^d, traces, POVMs, entropies), every application is a PDPC with B, E ≅ ℂ^d, and the bosonic modes of Sec. 2.5 enter only through Lemma 3 after truncation to Fock levels < d
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Theorem 1, p. 8

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Theorem 1, p. 8 (setup Sec. 3.1, p. 7).
Let `d` be prime, `C = (k, ℓ, s_x, s_z, H)` an EACSS code with `H` invertible, `|σ⟩_ABE` any
purification of a state `σ_AB` (`A = ℂ^d`), `Λ_{B^m}(z^m; y)` POVMs (for each `y ∈ F_d^{s_z+ℓ}`) with
`∑_z Tr[(|z⟩⟨z| ⊗ Λ(z, H_Z z)) σ^{⊗m}_{AB}] ≥ 1 − ϵ_Z` (18), and `Γ′_{A′^mB^m}(x^m; y)` POVMs (for each
`y ∈ F_d^{s_x+ℓ}`) with `∑_x d^{−m} Tr[Γ′(x; G_X x) Z^{−x}_{A′^m} σ^{⊗m}_{A′B} Z^{x}_{A′^m}] ≥ 1 − ϵ_X`
(19). Then the reduced state `Ψ_{ĀR̄}` of `|Ψ⟩ = W U_Γ U_Λ V |σ⟩^{⊗m}|0⟩_{A′^m}|0⟩_R̄` satisfies
`F(Φ_{ĀR̄}, Ψ_{ĀR̄}) ≥ 1 − (√ϵ_X + √ϵ_Z)²` (23), with `F` the root fidelity and `|Φ⟩_{ĀR̄}` the maximally
entangled state of `k` qudit pairs. -/
theorem theorem_1 (d m : ℕ) [Fact d.Prime] {β E : Type} [Fintype β] [DecidableEq β] [Fintype E]
    [DecidableEq E] (C : EACSSCode d m) (hH : IsUnit C.H.det) (σ : ZMod d × β × E → ℂ)
    (hσ : IsUnitVec σ)
    (Λ : (Fin m → ZMod d) → (C.ZIdx → ZMod d) → Matrix (Fin m → β) (Fin m → β) ℂ)
    (hΛ : ∀ y, IsPOVM fun z => Λ z y)
    (Γ' : (Fin m → ZMod d) → (C.XIdx → ZMod d) →
      Matrix ((Fin m → ZMod d) × (Fin m → β)) ((Fin m → ZMod d) × (Fin m → β)) ℂ)
    (hΓ : ∀ y, IsPOVM fun x => Γ' x y) (εZ εX : ℝ) (h18 : 1 - εZ ≤ succZ C σ Λ)
    (h19 : 1 - εX ≤ succX C σ Γ') :
    1 - (Real.sqrt εX + Real.sqrt εZ) ^ 2 ≤ outFid C σ Λ Γ' := by sorry

end PDPCPolar
