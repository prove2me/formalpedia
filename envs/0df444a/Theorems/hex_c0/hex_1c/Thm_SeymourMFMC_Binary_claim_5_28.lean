-- Prove2me | Theorems.hex_c0.hex_1c.Thm_SeymourMFMC_Binary_claim_5_28
-- name    : SeymourMFMC.Binary.claim_5_28
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:02.782626+00:00
-- url     : https://prove2.me/theorems/c01c1b10-36a7-5da9-a1b7-3fa181bcd45f
-- title:
--   Seymour (5.28)
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $Z_i\ne Z_j$, $u_i\in U_i^*$, and $B\in b(\mathbf L)$ has $u_i\in B$ and $B\cap Z=\emptyset$, then there exists $u_j\in B\cap U_j^*$ with $u_j\Rightarrow u_i$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 217, (5.28)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.28), p. 217: if `i ≠ j`, `uᵢ ∈ Uᵢ*`, and `B ∈ b(L)` has `uᵢ ∈ B` and
`B ∩ Z = ∅`, then there exists `uⱼ ∈ B ∩ Uⱼ*` with `uⱼ ⇒ uᵢ`. -/
theorem claim_5_28 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u : α) (hu : u ∈ Ustar L Zi) (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B)
    (hBZ : Disjoint B (Zset L)) :
    ∃ v ∈ B ∩ Ustar L Zj, Imp L Zj v u := by sorry
end SeymourMFMC.Binary
