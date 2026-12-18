-- Prove2me | Theorems.hex_d8.hex_c9.Thm_MittenQLDPC_theorem_4
-- name    : MittenQLDPC.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:51:07.868485+00:00
-- url     : https://prove2.me/theorems/d8c92e28-db82-5596-96ed-89dd7729fac5
-- title:
--   Theorem 4 — canonical basis of logical operators of $\mathrm{LP}(A,B)$ under square invertibility, $k=f_Af_B|G|$
-- statement:
--   Let $G$ be a finite group and $A\in\mathbb F_2[G]^{r_1\times c_1}$, $B\in\mathbb F_2[G]^{r_2\times c_2}$ ($r_1<c_1$, $r_2<c_2$) satisfy the square invertibility condition (Definition 16) with respect to the left and right regular representations, respectively; $f_A=c_1-r_1$, $f_B=c_2-r_2$. For free columns $\alpha$ of $A$, $\beta$ of $B$ and $g\in G$ let $Z^g_{\alpha,\beta}=(b(\operatorname{vec}(v_A^{\alpha,g}\otimes_{\mathcal R}w_B^{\beta,e})),0)$ (B4) and $X^g_{\alpha,\beta}=(b(\operatorname{vec}(w_A^{\alpha,g}\otimes_{\mathcal R}v_B^{\beta,e})),0)$ (B5), with the canonical vectors defined before the theorem. Then $\mathrm{LP}(A,B)$ has $k=f_Af_B|G|$ logical qubits and these operators form a canonical logical basis for them: $X^g_{\alpha,\beta}\in\ker H_Z$, $Z^g_{\alpha,\beta}\in\ker H_X$, $X^{g'}_{\alpha',\beta'}\cdot Z^g_{\alpha,\beta}=\delta_{\alpha\alpha'}\delta_{\beta\beta'}\delta_{gg'}$, with the conclusions of Lemma 1 (none is a stabilizer; their classes form dual bases of the logical spaces).
--
--   Differences from the source:
--   - reading: "These operators form a canonical logical basis for the k = f_A f_B |G| logical qubits" → lpK A B = f_A f_B |G|, IsCanonicalLogicalBasis (k, kernels, pairing δ) and IsSingleQubitLogicalBasis (the conclusions of Lemma 1); reason: the paper defines a canonical logical basis by the conditions of Lemma 1 with k the number of logical qubits (p. 33); the count k is part of the claim
--   - encoding: after possibly reordering columns, M = [M_free | M_pivot]; free coordinates indexed 1..f → pivot columns given by an embedding p : Fin r ↪ Fin c (any order); free columns indexed by the subtype FreeCol p of non-pivot columns; reason: every reordering is such an embedding; invertibility of the pivot block does not depend on the order of its columns; relabelling of the free index
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
--   - encoding: k = n − rank H_X − rank H_Z (A25) → cssDim / lpK computed in ℤ; reason: avoids truncated subtraction; same value
-- source:
--   arXiv:2607.28795v2, Theorem 4, p. 34

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 4** (Canonical basis of logical operators, arXiv:2607.28795v2, pp. 34-35). Let `G` be a
finite group, `A ∈ R^{r₁×c₁}` and `B ∈ R^{r₂×c₂}` (`r₁ < c₁`, `r₂ < c₂`) satisfy the square
invertibility condition (Definition 16) with respect to the left and right regular representations,
respectively (pivot columns `pA`, `pB`; `f_A = c₁ − r₁`, `f_B = c₂ − r₂` free columns). For free
columns `α` of `A`, `β` of `B` and `g ∈ G` let
`Z^g_{α,β} = (b(vec(v_A^{α,g} ⊗_R w_B^{β,e})), 0)` (B4) and
`X^g_{α,β} = (b(vec(w_A^{α,g} ⊗_R v_B^{β,e})), 0)` (B5). Then `LP(A, B)` has
`k = f_A f_B |G|` logical qubits, and these operators form a canonical logical basis for them:
`X^g_{α,β} ∈ ker H_Z`, `Z^g_{α,β} ∈ ker H_X`, `X^{g'}_{α',β'} · Z^g_{α,β} = δ_{αα'} δ_{ββ'} δ_{gg'}`,
with the conclusions of Lemma 1 (none is a stabilizer; their classes are dual bases of the logical
spaces). -/
theorem theorem_4 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ} (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂)
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (pA : Fin r₁ ↪ Fin c₁) (pB : Fin r₂ ↪ Fin c₂) (hA : SquareInvL A pA) (hB : SquareInvR B pB) :
    lpK A B = (((c₁ - r₁) * (c₂ - r₂) * Fintype.card G : ℕ) : ℤ) ∧
    IsCanonicalLogicalBasis (lpHX A B) (lpHZ A B)
      (fun t : FreeCol pA × FreeCol pB × G => thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2)
      (fun t : FreeCol pA × FreeCol pB × G => thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2) ∧
    IsSingleQubitLogicalBasis (lpHX A B) (lpHZ A B)
      (fun t : FreeCol pA × FreeCol pB × G => thm4X (r₁ := r₁) B pA pB t.1 t.2.1 t.2.2)
      (fun t : FreeCol pA × FreeCol pB × G => thm4Z (r₂ := r₂) A pA pB t.1 t.2.1 t.2.2) := by sorry

end MittenQLDPC
