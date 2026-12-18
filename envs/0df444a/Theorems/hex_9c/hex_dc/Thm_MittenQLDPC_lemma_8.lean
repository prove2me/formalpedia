-- Prove2me | Theorems.hex_9c.hex_dc.Thm_MittenQLDPC_lemma_8
-- name    : MittenQLDPC.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:36.132358+00:00
-- url     : https://prove2.me/theorems/9cdc8e5b-a13a-54d4-b321-2047b7b69692
-- title:
--   Lemma 8 — full row rank lets a shifted base-code codeword avoid the stabilizers
-- statement:
--   Suppose $L(A)$ and $R(B)$ have full row rank, with $r_1<c_1$ and $r_2<c_2$. Then (i) for every nonzero row vector $v_B\in\mathcal R^{1\times c_2}$ there are $i\in\{1,\dots,c_1\}$ and $g\in G$ with $e_igv_B\ne A^*S$ for every $S\in\mathcal R^{r_1\times c_2}$; (ii) for every nonzero column vector $u_A\in\mathcal R^{c_1}$ there are $j\in\{1,\dots,c_2\}$ and $g\in G$ with $u_Agf_j\ne TB$ for every $T\in\mathcal R^{c_1\times r_2}$.
--
--   Differences from the source:
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
--   - encoding: e_i g v_B (resp. u_A g f_j) with e_i, f_j standard basis vectors → the explicit c₁ × c₂ matrix with i-th row g v_B (resp. j-th column u_A g) and zeros elsewhere; "full row rank" as rank = number of rows; reason: the same matrix; definition of full row rank
-- source:
--   arXiv:2607.28795v2, Lemma 8, p. 61

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Lemma 8** (Avoiding the stabilizers, arXiv:2607.28795v2, p. 61). Suppose `L(A)` and `R(B)` have
full row rank, with `r₁ < c₁` and `r₂ < c₂`. Then
(i) for every nonzero row vector `v_B ∈ R^{1×c₂}` there are `i` and `g ∈ G` such that
`e_i g v_B ≠ A* S` for every `S ∈ R^{r₁×c₂}` (`e_i g v_B` is the `c₁ × c₂` matrix whose `i`-th row is
`g v_B` and whose other rows are zero);
(ii) for every nonzero column vector `u_A ∈ R^{c₁}` there are `j` and `g ∈ G` such that
`u_A g f_j ≠ T B` for every `T ∈ R^{c₁×r₂}` (`u_A g f_j` has `j`-th column `u_A g`, other columns
zero). -/
theorem lemma_8 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂) (hA : FullRowRank (matL A)) (hB : FullRowRank (matR B)) :
    (∀ vB : Fin c₂ → GA G, vB ≠ 0 → ∃ (i : Fin c₁) (g : G),
      ∀ S : Matrix (Fin r₁) (Fin c₂) (GA G),
        (fun i' j => if i' = i then gOf g * vB j else 0 : Matrix (Fin c₁) (Fin c₂) (GA G)) ≠
          conjT A * S) ∧
    (∀ uA : Fin c₁ → GA G, uA ≠ 0 → ∃ (j : Fin c₂) (g : G),
      ∀ T : Matrix (Fin c₁) (Fin r₂) (GA G),
        (fun i j' => if j' = j then uA i * gOf g else 0 : Matrix (Fin c₁) (Fin c₂) (GA G)) ≠
          T * B) := by sorry

end MittenQLDPC
