-- Prove2me | Theorems.hex_a8.hex_4d.Thm_P02_PairExchange
-- name    : P02_PairExchange
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:20:21.09489+00:00
-- url     : https://prove2.me/theorems/a84d4787-b822-5f15-9d8a-f814ae214d87
-- title:
--   Symmetry and exchange force a common off-diagonal additive offset
-- statement:
--   Let α be an index type with decidable equality, possibly infinite, and fix distinct a,b in α. Let u : α → Int and v : α → α → Int satisfy v(i,j) = v(j,i) for all i,j. Suppose that for every pairwise distinct i,j,k we have v(i,k) − v(j,k) = u(i) − u(j). Then there is an integer q equal to offset u v a b = v(a,b) − u(a) − u(b) such that v(i,j) = u(i) + u(j) + q whenever i ≠ j.
-- source:
--   P02 exchange argument, PairExchange.offsetConstant and PairExchange.pairAdditive. The explicit witness is retained in the conclusion.

import Definitions.hex_c7.hex_44.Def_P02_PairExchangeModel

theorem P02_PairExchange : PairExchange.Statement := by sorry
