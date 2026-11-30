-- Prove2me | Theorems.hex_52.hex_96.Thm_SeymourMFMC_Binary_claim_5_29
-- name    : SeymourMFMC.Binary.claim_5_29
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:03.415047+00:00
-- url     : https://prove2.me/theorems/52968de3-a02a-50d3-817f-5c221cdae16f
-- title:
--   Seymour (5.29)
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $u_i\in U_i^*$, $u_j\in U_j^*$ ($Z_i\ne Z_j$), $u_i\Rightarrow u_j$, and some $B\in b(\mathbf L)$ has $u_i\in B$ and $B\cap Z=\emptyset$, then $u_j\Rightarrow u_i$ (so $u_i\sim u_j$).
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 217, (5.29)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.29), p. 217: if `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*`, `uᵢ ⇒ uⱼ`, and some `B ∈ b(L)`
has `uᵢ ∈ B` and `B ∩ Z = ∅`, then `uᵢ ∼ uⱼ`. -/
theorem claim_5_29 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B) (hBZ : Disjoint B (Zset L)) :
    Imp L Zj v u := by sorry
end SeymourMFMC.Binary
