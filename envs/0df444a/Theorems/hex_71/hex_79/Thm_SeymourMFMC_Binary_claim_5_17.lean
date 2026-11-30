-- Prove2me | Theorems.hex_71.hex_79.Thm_SeymourMFMC_Binary_claim_5_17
-- name    : SeymourMFMC.Binary.claim_5_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:02.648135+00:00
-- url     : https://prove2.me/theorems/71798c18-f145-50b9-9cce-1ebbfdb82b9d
-- title:
--   Seymour (5.17): $p\ge 4$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Then the number $p$ of classes $Z_1,\dots,Z_p$ of $Z$ is at least $4$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 212-213, (5.17)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.17), p. 212: `p ≥ 4`, i.e. there are at least four classes `Zᵢ`. -/
theorem claim_5_17 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L) :
    4 ≤ (Zblocks L).card := by sorry
end SeymourMFMC.Binary
