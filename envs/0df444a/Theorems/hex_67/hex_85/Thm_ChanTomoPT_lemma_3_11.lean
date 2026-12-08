-- Prove2me | Theorems.hex_67.hex_85.Thm_ChanTomoPT_lemma_3_11
-- name    : ChanTomoPT.lemma_3_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:52.957212+00:00
-- url     : https://prove2.me/theorems/6785d0a0-49dc-57a5-8dcf-c57b41b6147b
-- title:
--   Lemma 3.11 — |ψ⟩^{⊗n} = ⊕_λ |I_{P_λ}⟩⟩ ⊗ |ψ_λ⟩
-- statement:
--   Let $|\psi\rangle\in H_A\otimes H_B\cong\mathbb C^{d_1}\otimes\mathbb C^{d_2}$ and $s=\min\{d_1,d_2\}$. Then $|\psi\rangle^{\otimes n}=\bigoplus_{\lambda\vdash_sn}|I_{P_\lambda}\rangle\!\rangle\otimes|\psi_\lambda\rangle$ with $|\psi_\lambda\rangle\in Q^{d_1}_{A,\lambda}\otimes Q^{d_2}_{B,\lambda}$ and $|I_{P_\lambda}\rangle\!\rangle$ the unnormalized maximally entangled vector of $P_{A,\lambda}\otimes P_{B,\lambda}$ in Young's orthogonal basis.
--
--   Differences from the source:
--   - encoding: direct-sum decomposition → coefficients in the product of two Schur–Weyl bases: ψ_λ(q_A, q_B) when the labels agree and the tableaux agree, 0 otherwise; reason: coordinate form of the same statement; λ ⊢_s n is automatic
--   - reading: choice of orthonormal bases of the multiplicity spaces Q_λ fixed arbitrarily → stated for every choice of orthonormal bases of the multiplicity spaces Q_λ; reason: the page fixes an arbitrary one; the claim holds for each
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 3.11, p. 26

import Mathlib
import Definitions.hex_f2.hex_71.Def_ChanTomoPT_SchurWeyl

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 3.11** (arXiv:2604.17369v2, Lemma 3.11, p. 26). Let `|ψ⟩ ∈ H_A ⊗ H_B ≅ ℂ^{d1} ⊗ ℂ^{d2}`
and `s = min{d1, d2}`. Then `|ψ⟩^{⊗n} = ⊕_{λ ⊢_s n} |I_{P_λ}⟩⟩ ⊗ |ψ_λ⟩` with
`|ψ_λ⟩ ∈ Q^{d1}_{A,λ} ⊗ Q^{d2}_{B,λ}` and `|I_{P_λ}⟩⟩ = ∑_t |t⟩|t⟩` the unnormalized maximally
entangled vector of `P_{A,λ} ⊗ P_{B,λ}` in Young's orthogonal basis.

In coordinates: in the product of any two Schur–Weyl bases `SA`, `SB` (Young's orthogonal basis on
`P_λ`, arbitrary orthonormal bases of the `Q_λ`), the coefficient of `|ψ⟩^{⊗n}` at
`(|t⟩ ⊗ |q_A⟩) ⊗ (|u⟩ ⊗ |q_B⟩)` is `ψ_λ(q_A, q_B)` when both labels are the same diagram `λ` and the
tableaux agree (`t = u`), and `0` otherwise. Only diagrams with at most `s` rows carry an index of
both bases, which is the range `λ ⊢_s n`. -/
theorem lemma_3_11 {d1 d2 n : ℕ} (SA : SWBasis (Fin d1) n) (SB : SWBasis (Fin d2) n)
    (ψ : Fin d1 × Fin d2 → ℂ) :
    ∃ ψlam : SA.Q → SB.Q → ℂ, ∀ (ca : (q : SA.Q) × SYT (SA.lab q)) (cb : (q : SB.Q) × SYT (SB.lab q)),
      swCoeff2 SA SB (fun x => ∏ j, ψ (x.1 j, x.2 j)) ca cb =
        if SA.lab ca.1 = SB.lab cb.1 ∧ ca.2.1 = cb.2.1 then ψlam ca.1 cb.1 else 0 := by sorry

end ChanTomoPT
