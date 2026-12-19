-- Prove2me | Theorems.hex_b1.hex_fc.Thm_P06_AllOrdersGroupedSelectorExactBitResult
-- name    : P06_AllOrdersGroupedSelectorExactBitResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T13:24:47.64849+00:00
-- url     : https://prove2.me/theorems/b1fc7076-a5a2-553b-8ec9-7126b8e36bbd
-- title:
--   All-orders grouped selector exact-bit result
-- statement:
--   For each n ≥ 2 and each ordering of the explicit 2n clauses, the previous grouped/native/DAG proposition holds. Some actual first-failure selector has a Boolean-cube polynomial representative of ordinary total degree exactly n. Every position has a multilinear representative of ordinary total degree at most n, and that representative is unique among multilinear polynomials. The concrete framed Bool stream for the 4n−1-gate DAG is decodable and has length at most 1 + 3(4n−1)(2 Nat.clog 2 (4n)+2); lengths for n=2 and n=3 are 73 and 137. These are gate-count, ordinary-degree, and finite bit-length facts, not a formal running-time or polynomial-time claim.
-- source:
--   P06 selector-order research artifacts and the published P06_AllOrdersGroupedSelectorNativeCompleteDefinition; no runtime or originality claim.

import Definitions.hex_26.hex_34.Def_P06_AllOrdersGroupedSelectorExactBitDefinition

theorem P06_AllOrdersGroupedSelectorExactBitResult {n : Nat} (hn : 2 ≤ n) : ∀ π : Equiv.Perm (Fin (2 * n)), P06_AllOrdersGroupedSelectorExactBitDefinition n hn π := by sorry
