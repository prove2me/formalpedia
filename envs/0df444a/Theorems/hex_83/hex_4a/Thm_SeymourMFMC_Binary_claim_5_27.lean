-- Prove2me | Theorems.hex_83.hex_4a.Thm_SeymourMFMC_Binary_claim_5_27
-- name    : SeymourMFMC.Binary.claim_5_27
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:27.364009+00:00
-- url     : https://prove2.me/theorems/834ac2a1-4615-437b-ab58-987ef0aab6f0
-- title:
--   Seymour (5.27)
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $u_i\in U_i^*$, $u_j,u_j'\in U_j^*$ ($Z_i\ne Z_j$) and $u_j'\Rightarrow u_i\Rightarrow u_j$, then $u_j'\sim u_i\sim u_j$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 217, (5.27)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.27), p. 217: if `uᵢ ∈ Uᵢ*`, `uⱼ, uⱼ' ∈ Uⱼ*` and `uⱼ' ⇒ uᵢ ⇒ uⱼ`, then
`uⱼ' ∼ uᵢ ∼ uⱼ`. -/
theorem claim_5_27 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v v' : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hv' : v' ∈ Ustar L Zj)
    (hv'u : Imp L Zj v' u) (huv : Imp L Zi u v) :
    (Imp L Zi u v' ∧ Imp L Zj v' u) ∧ (Imp L Zi u v ∧ Imp L Zj v u) := by sorry
end SeymourMFMC.Binary
