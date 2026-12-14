-- Prove2me | Theorems.hex_83.hex_75.Thm_MittenQLDPC_lemma_7
-- name    : MittenQLDPC.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:47.311688+00:00
-- url     : https://prove2.me/theorems/837548ea-74e0-5be2-9252-c881b0059043
-- title:
--   Lemma 7 — kernels and row spaces of $H_X$, $H_Z$ over the ring
-- statement:
--   Let $H_X$, $H_Z$ be the check matrices of $\mathrm{LP}(A,B)$ (Definition 10). The map $(V,U)\mapsto(b(\operatorname{vec}V),b(\operatorname{vec}U))$ is an $\mathbb F_2$-linear bijection $\mathcal R^{c_1\times c_2}\oplus\mathcal R^{r_1\times r_2}\to\mathbb F_2^{(c_1c_2+r_1r_2)|G|}$ under which (i) $\ker H_X=\{AV+UB=0\}$ and $\ker H_Z=\{VB^*+A^*U=0\}$; (ii) $\operatorname{rowspace}H_X=\{(A^*S,SB^*):S\in\mathcal R^{r_1\times c_2}\}$ and $\operatorname{rowspace}H_Z=\{(TB,AT):T\in\mathcal R^{c_1\times r_2}\}$.
--
--   Differences from the source:
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
--   - encoding: "F2-linear bijection" → Function.Bijective together with additivity of (V, U) ↦ qvec V U; reason: over F2 additivity is linearity (the only scalars are 0 and 1)
-- source:
--   arXiv:2607.28795v2, Lemma 7, p. 60

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 7** (Kernels and row spaces over the ring, arXiv:2607.28795v2, p. 60). For the check
matrices of `LP(A, B)`, the map `(V, U) ↦ (b(vec V), b(vec U))` is an `F₂`-linear bijection
`R^{c₁×c₂} ⊕ R^{r₁×r₂} → F₂^{(c₁c₂+r₁r₂)|G|}`, under which
(i) `ker H_X = {A V + U B = 0}` and `ker H_Z = {V B* + A* U = 0}`;
(ii) `rowspace H_X = {(A* S, S B*) : S ∈ R^{r₁×c₂}}` and
`rowspace H_Z = {(T B, A T) : T ∈ R^{c₁×r₂}}`. -/
theorem lemma_7 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    Function.Bijective (fun p : Matrix (Fin c₁) (Fin c₂) (GA G) × Matrix (Fin r₁) (Fin r₂) (GA G) =>
      qvec p.1 p.2) ∧
    (∀ (V V' : Matrix (Fin c₁) (Fin c₂) (GA G)) (U U' : Matrix (Fin r₁) (Fin r₂) (GA G)),
      qvec (V + V') (U + U') = qvec V U + qvec V' U') ∧
    (∀ (V : Matrix (Fin c₁) (Fin c₂) (GA G)) (U : Matrix (Fin r₁) (Fin r₂) (GA G)),
      lpHX A B *ᵥ qvec V U = 0 ↔ A * V + U * B = 0) ∧
    (∀ (V : Matrix (Fin c₁) (Fin c₂) (GA G)) (U : Matrix (Fin r₁) (Fin r₂) (GA G)),
      lpHZ A B *ᵥ qvec V U = 0 ↔ V * conjT B + conjT A * U = 0) ∧
    (∀ x, x ∈ rowSpace (lpHX A B) ↔
      ∃ S : Matrix (Fin r₁) (Fin c₂) (GA G), x = qvec (conjT A * S) (S * conjT B)) ∧
    (∀ x, x ∈ rowSpace (lpHZ A B) ↔
      ∃ T : Matrix (Fin c₁) (Fin r₂) (GA G), x = qvec (T * B) (A * T)) := by sorry

end MittenQLDPC
