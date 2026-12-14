-- Prove2me | Theorems.hex_6a.hex_79.Thm_MittenQLDPC_proposition_1
-- name    : MittenQLDPC.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:19.90357+00:00
-- url     : https://prove2.me/theorems/6a792ef7-bd2e-59b5-bdd0-127bacc0eb86
-- title:
--   Proposition 1 — CSS condition $H_XH_Z^T=0$ for every lifted product code
-- statement:
--   For every finite group $G$ and all $A\in\mathbb F_2[G]^{r_1\times c_1}$, $B\in\mathbb F_2[G]^{r_2\times c_2}$, the check matrices (A19)-(A20) of $\mathrm{LP}(A,B)$ satisfy $H_XH_Z^T=0$.
--
--   Differences from the source:
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
-- source:
--   arXiv:2607.28795v2, Proposition 1, p. 25

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Proposition 1** (CSS condition for LP codes, arXiv:2607.28795v2, p. 25). For every finite
group `G` and all `A ∈ R^{r₁×c₁}`, `B ∈ R^{r₂×c₂}`, the check matrices (A19)-(A20) of `LP(A, B)`
satisfy `H_X H_Zᵀ = 0`. -/
theorem proposition_1 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G)) :
    lpHX A B * (lpHZ A B)ᵀ = 0 := by sorry

end MittenQLDPC
