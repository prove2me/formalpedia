-- Prove2me | Theorems.hex_71.hex_09.Thm_ChanTomoPT_lemma_7_11
-- name    : ChanTomoPT.lemma_7_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:10.688765+00:00
-- url     : https://prove2.me/theorems/71098738-5ec1-503b-98ca-308731f759b4
-- title:
--   Lemma 7.11 — Weingarten formula for E[tr(UB₁U†A₁ ⋯ UBₙU†Aₙ)]
-- statement:
--   Let $U\in\mathbb U_d$ be Haar random and $A_i,B_i$ complex $d\times d$ matrices. Then $\mathbb E[\operatorname{tr}(UB_1U^\dagger A_1\cdots UB_nU^\dagger A_n)]=\sum_{\alpha,\beta\in S_n}\mathrm{Wg}(\beta\alpha^{-1},d)\operatorname{tr}_{\beta^{-1}}(B_1,\dots,B_n)\operatorname{tr}_{\alpha\gamma_n}(A_1,\dots,A_n)$, $\gamma_n=(12\dots n)$.
--
--   Differences from the source:
--   - reading: sequence {A_i, B_i}_{i=1}^n → n ≥ 1; reason: the trace of the product is defined for a nonempty sequence (γ_n ∈ S_n)
--   - encoding: Wg, γ_n, products of permutations, cycle order → Wg = pseudo-inverse of the Gram matrix; γ_n = finRotate n; αγ_n = α ∘ γ_n; product along i, σ(i), …; reason: Lean conventions; checked on n = 1, 2 and on B_i = I, A_i = I
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.11, p. 71

import Mathlib
import Definitions.hex_04.hex_ed.Def_ChanTomoPT_Weingarten
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.11** (arXiv:2604.17369v2, Lemma 7.11, p. 71). Let `U ∈ U_d` be Haar random and
`{A_i, B_i}_{i=1}^n` complex `d × d` matrices. Then
`E[tr(U B_1 U† A_1 U ⋯ U B_n U† A_n)] =
  ∑_{α,β∈S_n} Wg(β α⁻¹, d) tr_{β⁻¹}(B_1, …, B_n) tr_{α γ_n}(A_1, …, A_n)` (162),
`γ_n = (1 2 … n)`, `tr_σ(M_1, …, M_n) = ∏_{cycles C of σ} tr(∏_{i∈C} M_i)`.

`n ≥ 1` (the sequence `i = 1, …, n` is nonempty); indices are `0, …, n−1`, `γ_n` is
`finRotate n` (`i ↦ i + 1 mod n`), products of permutations are compositions (`α γ_n = α ∘ γ_n`),
`Wg` is the Weingarten function (pseudo-inverse of the Gram matrix `d^{#cycles(σ τ⁻¹)}`), and the
product inside a cycle is taken along `i, σ(i), σ²(i), …`. -/
theorem lemma_7_11 (n d : ℕ) (hn : 0 < n) (A B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    ∫ U, Matrix.trace (List.ofFn fun i => (U : Matrix (Fin d) (Fin d) ℂ) * B i *
        star (U : Matrix (Fin d) (Fin d) ℂ) * A i).prod
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin d) =
      ∑ α : Equiv.Perm (Fin n), ∑ β : Equiv.Perm (Fin n),
        Wg n d (β * α⁻¹) * trPerm β⁻¹ B * trPerm (α * finRotate n) A := by sorry

end ChanTomoPT
