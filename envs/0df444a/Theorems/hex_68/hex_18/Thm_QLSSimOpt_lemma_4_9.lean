-- Prove2me | Theorems.hex_68.hex_18.Thm_QLSSimOpt_lemma_4_9
-- name    : QLSSimOpt.lemma_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:04.846411+00:00
-- url     : https://prove2.me/theorems/6818795a-b343-55d9-a70f-076026bc4ced
-- title:
--   Lemma 4.9 — exact kernel alignment: for a real compilation U_fin, (⟨0|_A ⊗ P)U_fin(|0⟩_A|e⟩) = βu with β real
-- statement:
--   For every circuit $U_{\rm fin}$ of the real compilation class of the preparation transducer $S$ of (25) (controlled $S^\circ$, controlled $U_H$ and $R_e$ calls, real label-conditioned clock and control gates on any number $t$ of clock and ancilla qubits) — in particular for $U_{\rm fin}=$ `ImplementTransducer(S; κ, ŝ)` — every input of the upper-bound normalization ($\kappa\ge2$, $\hat s>0$, $A$ Hermitian invertible, $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, $\|b\|=1$) and every Hermitian unitary $U_H$ with signal-zero block $H/\alpha_H$: with $|\Psi\rangle=U_{\rm fin}(|0\rangle_A|e\rangle_{GD})$, $A=SBTE$, there is a real $\beta$ with $(\langle0|_A\otimes P)|\Psi\rangle=\beta|u\rangle$ (29).
--
--   Differences from the source:
--   - generalization: "U_fin = ImplementTransducer(S; κ, ŝ) be its real finite implementation" → every circuit of the real compilation class `CompCircuit t` (any length, any t); reason: the proof (p. 20) uses only S°L = L, 𝒪L = L and the reality of the TE gates, which hold for every member; Proposition A.2's circuit is a member
--   - generalization: U_H of Proposition 4.3 → every Hermitian unitary U_H with signal-zero block H/α_H; reason: the proof uses only U_H² = I and (14)
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: direct sums H₀ ⊕ K₁ ⊕ K₂ (and the five spaces of (23)) in one shared workspace with a label register → label ⊗ signal ⊗ GD index types (`Fin 3 × β`, `Fin 8 × β`); the work unitaries act as the identity off the active spaces; reason: the shared-workspace tables of pp. 14 and 18; identity on unused label/signal states as stated for labels 5-7 (p. 18)
--   - generalization: the estimate promise 3s/8 ≤ ŝ ≤ 5s/2 under which ImplementTransducer(S; κ, ŝ) is built (Algorithm 2, Proposition A.2) → any ŝ > 0; reason: the invariance argument (p. 20) uses only that r of (21) is real with |r| < 1 and √(1 − r²) real, which holds for every ŝ > 0; the paper's estimates are instances
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 4.9, p. 19

import Mathlib
import Definitions.hex_45.hex_a0.Def_QLSSimOpt_Compile

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 4.9 (exact kernel alignment), arXiv:2609.33686v1, pp. 19–20, for every circuit of the real
compilation class of the preparation transducer `S` of (25) (controlled `S°`, controlled `U_H` and
`R_e` calls, real label-conditioned clock and control gates), in particular for
`U_fin = ImplementTransducer(S; κ, ŝ)`: for every input of the upper-bound normalization and every
Hermitian unitary `U_H` block-encoding `H/α_H`, with `|Ψ⟩ = U_fin(|0⟩_A|e⟩_GD)` there is a real `β`
with `(⟨0|_A ⊗ P)|Ψ⟩ = β|u⟩` (29). -/
theorem lemma_4_9 {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (κ ŝ : ℝ) (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (b₀ : β)
    (UH : Matrix (β × (Fin 4 × ι)) (β × (Fin 4 × ι)) ℂ) (t : ℕ) (U : CompCircuit t)
    (hκ : 2 ≤ κ) (hŝ : 0 < ŝ) (hA : A.IsHermitian) (hAu : IsUnit A) (hA1 : specNorm A ≤ 1)
    (hAinv : specNorm A⁻¹ ≤ κ) (hb : ‖b‖ = 1)
    (hUH : IsHermBlockUnitary b₀ UH ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A)) :
    ∃ β' : ℝ,
      act (kerP κ A)
          (projZeroA t b₀
            (act (U.mat (prepWorkSB κ ŝ b₀) UH (reflAbout (inputE b))) (zeroA t b₀ (inputE b)))) =
        (β' : ℂ) • targetU κ A b := by sorry

end QLSSimOpt
