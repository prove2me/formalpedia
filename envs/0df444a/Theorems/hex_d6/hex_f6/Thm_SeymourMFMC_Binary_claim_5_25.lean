-- Prove2me | Theorems.hex_d6.hex_f6.Thm_SeymourMFMC_Binary_claim_5_25
-- name    : SeymourMFMC.Binary.claim_5_25
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:02.218841+00:00
-- url     : https://prove2.me/theorems/d6f6bea6-1b59-5842-bfa9-fc59866b9c23
-- title:
--   Seymour (5.25): converse of (5.24)
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $u_i\in U_i^*$, $u_j\in U_j^*$ ($Z_i\ne Z_j$), $x_i\in Z_i$, $x_j\in Z_j$ and $\{x_i,u_i,x_j,u_j\}$ is a circuit, then $u_i\Rightarrow u_j$ and $u_j\Rightarrow u_i$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 216, (5.25)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.25), p. 216: if `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*`, `xᵢ ∈ Zᵢ`, `xⱼ ∈ Zⱼ` and
`{xᵢ, uᵢ, xⱼ, uⱼ}` is a circuit, then `uᵢ ∼ uⱼ`. -/
theorem claim_5_25 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v xi xj : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hxi : xi ∈ Zi)
    (hxj : xj ∈ Zj) (hC : IsCircuit L {xi, u, xj, v}) :
    Imp L Zi u v ∧ Imp L Zj v u := by sorry
end SeymourMFMC.Binary
