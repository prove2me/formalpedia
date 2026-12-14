-- Prove2me | Theorems.hex_4c.hex_a2.Thm_MittenQLDPC_lemma_2
-- name    : MittenQLDPC.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:21.831475+00:00
-- url     : https://prove2.me/theorems/4ca2ea11-15f9-58df-8437-4a92da9cd1cc
-- title:
--   Lemma 2 — under square invertibility, kernels are determined by free coordinates and cokernel classes have unique free-supported representatives
-- statement:
--   Let $A\in\mathcal R^{r_1\times c_1}$ satisfy the square invertibility condition with respect to $L$ and $B\in\mathcal R^{r_2\times c_2}$ with respect to $R$ ($r_1<c_1$, $r_2<c_2$). Then (1) every element of $V_A=\ker L(A)$ and of $V_B=\ker R(B)$ is uniquely determined by its free coordinates, and every assignment of free coordinates occurs (the free-coordinate projection is a bijection); (2) every class of $W_A=\mathbb F_2^{|G|c_1}/\operatorname{im}L(A^*)$ and of $W_B=\mathbb F_2^{|G|c_2}/\operatorname{im}R(B^*)$ has a unique representative supported only on the free coordinates.
--
--   Differences from the source:
--   - reading: "every element of V_A and V_B is uniquely determined by its free coordinates" → the free-coordinate projection V_A → F2^{|G| f_A} (resp. V_B) is bijective (injective = the printed uniqueness; surjective = existence); reason: the text after the proof (p. 36) uses existence to define v_A^{α,g}, v_B^{β,g}; the injectivity half is the printed statement
--   - encoding: after possibly reordering columns, M = [M_free | M_pivot]; free coordinates indexed 1..f → pivot columns given by an embedding p : Fin r ↪ Fin c (any order); free columns indexed by the subtype FreeCol p of non-pivot columns; reason: every reordering is such an embedding; invertibility of the pivot block does not depend on the order of its columns; relabelling of the free index
-- source:
--   arXiv:2607.28795v2, Lemma 2, p. 35

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 2** (arXiv:2607.28795v2, p. 35). Let `A ∈ R^{r₁×c₁}` satisfy the square invertibility
condition with respect to `L` (pivot columns `pA`) and `B ∈ R^{r₂×c₂}` with respect to `R`
(pivot columns `pB`). Then
1. every element of `V_A = ker L(A)` and of `V_B = ker R(B)` is uniquely determined by its free
   coordinates — the projection onto the free coordinates is a bijection onto `F₂^{|G| f_A}`
   (resp. `F₂^{|G| f_B}`);
2. every class of `W_A = F₂^{|G|c₁} / im L(A*)` and of `W_B = F₂^{|G|c₂} / im R(B*)` has a unique
   representative supported only on the free coordinates. -/
theorem lemma_2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    Function.Bijective (fun v : LinearMap.ker (Matrix.mulVecLin (matL A)) =>
      fun q : FreeCol pA × G => (v : Fin c₁ × G → ZMod 2) (q.1.1, q.2)) ∧
    Function.Bijective (fun v : LinearMap.ker (Matrix.mulVecLin (matR B)) =>
      fun q : FreeCol pB × G => (v : Fin c₂ × G → ZMod 2) (q.1.1, q.2)) ∧
    (∀ w : Fin c₁ × G → ZMod 2, ∃! w' : Fin c₁ × G → ZMod 2,
      (∀ q : Fin c₁ × G, q.1 ∈ Set.range pA → w' q = 0) ∧
      w - w' ∈ LinearMap.range (Matrix.mulVecLin (matL (conjT A)))) ∧
    (∀ w : Fin c₂ × G → ZMod 2, ∃! w' : Fin c₂ × G → ZMod 2,
      (∀ q : Fin c₂ × G, q.1 ∈ Set.range pB → w' q = 0) ∧
      w - w' ∈ LinearMap.range (Matrix.mulVecLin (matR (conjT B)))) := by sorry

end MittenQLDPC
