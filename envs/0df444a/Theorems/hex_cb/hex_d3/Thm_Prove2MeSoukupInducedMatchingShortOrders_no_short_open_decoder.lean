-- Prove2me | Theorems.hex_cb.hex_d3.Thm_Prove2MeSoukupInducedMatchingShortOrders_no_short_open_decoder
-- name    : Prove2MeSoukupInducedMatchingShortOrders.no_short_open_decoder
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:56:22.359032+00:00
-- url     : https://prove2.me/theorems/cbd33a19-7696-5981-956c-d40b64a0e24e
-- title:
--   No open comparison decoder below the ordinal square on either induced factor
-- statement:
--   For a witness on ℵ₁ vertices, no uncountable induced subgraph of either factor can express its adjacency by a relatively open acceptance set of countably many well-order comparisons all of types below ω₁². [Original source](https://arxiv.org/html/2610.08027v1#S1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/DIRECTED-OPEN.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/soukup-complementary-graph-product/ORDINAL-REVIEW.md)
-- source:
--   Soukup, Problem 1.4, ZFC induced-matching and short ordinal comparison obstructions, https://arxiv.org/html/2610.08027v1#S1

import Definitions.hex_5d.hex_ee.Def_Prove2MeSoukupInducedMatchingShortOrders

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

theorem Prove2MeSoukupInducedMatchingShortOrders.no_short_open_decoder {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    ¬ ShortOpen ((factor G b).induce Y) := by sorry
