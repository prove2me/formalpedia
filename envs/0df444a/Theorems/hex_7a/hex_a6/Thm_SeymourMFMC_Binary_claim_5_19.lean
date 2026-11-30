-- Prove2me | Theorems.hex_7a.hex_a6.Thm_SeymourMFMC_Binary_claim_5_19
-- name    : SeymourMFMC.Binary.claim_5_19
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:15.549899+00:00
-- url     : https://prove2.me/theorems/7aa60934-1e46-419a-a314-f0226f9409eb
-- title:
--   Seymour (5.19): $Z\cup U_i^*$ meets every blocker member
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Let $U_i^*$ be the set of initial elements of $\mathbf L_i=\mathbf L/Z_i$ lying in $U_i$. Then $Z\cup U_i^*$ meets every member of $b(\mathbf L)$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 214, (5.19)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.19), p. 214: for each class `Zᵢ`, `Z ∪ Uᵢ*` meets every member of `b(L)`. -/
theorem claim_5_19 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ∀ B ∈ blocker L, (B ∩ (Zset L ∪ Ustar L Zi)).Nonempty := by sorry
end SeymourMFMC.Binary
