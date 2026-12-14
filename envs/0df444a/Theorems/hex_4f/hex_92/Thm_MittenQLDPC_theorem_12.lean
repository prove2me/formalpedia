-- Prove2me | Theorems.hex_4f.hex_92.Thm_MittenQLDPC_theorem_12
-- name    : MittenQLDPC.theorem_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:21.277484+00:00
-- url     : https://prove2.me/theorems/4f92e034-64df-5441-ae60-280fa64a5831
-- title:
--   Theorem 12 — distance ceiling 14 for $2\times4$ abelian base matrices of check weight $\le9$
-- statement:
--   Let $G$ be a finite abelian group and $A\in\mathbb F_2[G]^{2\times4}$, paired with itself ($B=A$). With $W=W(A)$, $R_i=\sum_jW_{ij}$, $C_j=\sum_iW_{ij}$, $R=\max_iR_i$, $C=\max_jC_j$: if the check weight satisfies $w_{\rm ch}=R+C\le9$ (G29), then the lifted product code $\mathrm{LP}(A,A)$ has distance $d_q\le14$. (Stated as printed, with no full-row-rank hypothesis.)
--
--   Differences from the source:
--   - encoding: "a 2 × 4 ring matrix over a commutative group algebra F2[G]"; w_ch = max_{(i_a,i_b)} (R_{i_a} + C_{i_b}) = R + C ≤ 9 (G29) → G a finite CommGroup, A : Matrix (Fin 2) (Fin 4) (GA G); hypothesis (sup_i R_i) + (sup_j C_j) ≤ 9; reason: F2[G] is commutative iff G is abelian; the max of the sum equals R + C (Definition 26)
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Theorem 12, p. 68

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 12** (Distance ceiling for LP codes at check weight ≤ 9 with 2 × 4 classical base
matrix, arXiv:2607.28795v2, p. 68), as printed. Let `A` be a `2 × 4` matrix over a commutative group
algebra `F₂[G]` (`G` finite abelian), paired with itself (`B = A`). With `W = W(A)`,
`R_i = Σ_j W_{ij}`, `C_j = Σ_i W_{ij}`, `R = max_i R_i`, `C = max_j C_j`: if the check weight of the
LP code satisfies `w_ch = R + C ≤ 9` (G29), then the distance of `LP(A, A)` satisfies `d_q ≤ 14`. -/
theorem theorem_12 {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (A : Matrix (Fin 2) (Fin 4) (GA G))
    (hw : (Finset.univ.sup fun i => rowSum A i) + (Finset.univ.sup fun j => colSum A j) ≤ 9) :
    lpD A A ≤ 14 := by sorry

end MittenQLDPC
