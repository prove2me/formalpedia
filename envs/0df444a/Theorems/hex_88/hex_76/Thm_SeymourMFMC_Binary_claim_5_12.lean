-- Prove2me | Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
-- name    : SeymourMFMC.Binary.claim_5_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.239733+00:00
-- url     : https://prove2.me/theorems/887601cf-f131-5afb-afb0-b912db1f39fd
-- title:
--   Seymour (5.12): $Z$ is closed under $\to$ predecessors
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. With $Z$ as in (5.11), if $x\in Z$ and $y\to x$ then $y\in Z$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 211, (5.12)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.12), p. 211: if `x ∈ Z` and `y → x` then `y ∈ Z`. -/
theorem claim_5_12 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x y : α) (hx : x ∈ Zset L) (hyx : Arrow L y x) : y ∈ Zset L := by sorry
end SeymourMFMC.Binary
