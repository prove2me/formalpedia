-- Prove2me | Theorems.hex_d5.hex_b5.Thm_SeymourMFMC_Binary_claim_5_11
-- name    : SeymourMFMC.Binary.claim_5_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:16.479395+00:00
-- url     : https://prove2.me/theorems/d5b58956-5dd5-551f-806f-e4d3cd357bcf
-- title:
--   Seymour (5.11): every element outside $Z$ is pointed to from $Z$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Let $Z=\{z\in E(\mathbf L):$ for each $x$, if $x\to z$ then $z\to x\}$. Then for each $x\in E(\mathbf L)-Z$ there is $z\in Z$ with $z\to x$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 210, (5.11)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.11), p. 210: for each `x ∈ E(L) − Z` there exists `z ∈ Z` with `z → x`. -/
theorem claim_5_11 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) (hxZ : x ∉ Zset L) :
    ∃ z ∈ Zset L, Arrow L z x := by sorry
end SeymourMFMC.Binary
