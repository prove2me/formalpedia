-- Prove2me | Theorems.hex_d1.hex_11.Thm_SeymourMFMC_Binary_claim_5_14
-- name    : SeymourMFMC.Binary.claim_5_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:51.647818+00:00
-- url     : https://prove2.me/theorems/d111f488-a5e3-58b1-a5f6-94ccc2d55e17
-- title:
--   Seymour (5.14): predecessors in $Z$ are parallel
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $z\in Z$, $y_1\to z$ and $y_2\to z$, then $y_1\in\langle y_2\rangle$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 211, (5.14)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.14), p. 211: if `z ∈ Z`, `y₁ → z` and `y₂ → z`, then `y₁ ∈ ⟨y₂⟩`. -/
theorem claim_5_14 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (z y₁ y₂ : α) (hz : z ∈ Zset L) (h₁ : Arrow L y₁ z) (h₂ : Arrow L y₂ z) :
    y₁ ∈ point L y₂ := by sorry
end SeymourMFMC.Binary
