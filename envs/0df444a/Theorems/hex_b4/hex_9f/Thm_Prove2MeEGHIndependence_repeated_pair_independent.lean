-- Prove2me | Theorems.hex_b4.hex_9f.Thm_Prove2MeEGHIndependence_repeated_pair_independent
-- name    : Prove2MeEGHIndependence.repeated_pair_independent
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:29:16.623608+00:00
-- url     : https://prove2.me/theorems/b49f9e6f-aca8-5474-87ba-e8922e9023d6
-- title:
--   Erdős–Galvin–Hajnal repeated-pair partition, relative independence
-- statement:
--   Assuming ZFC has a model, ZFC has both a model with and a model without a triple system on the first uncountable ordinal that has no uncountable independent set and omits the four triples abc, abd, cde and aef on six distinct vertices. [Original paper](https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-galvin-hajnal-repeated-pair-partition/PROOF.md) · [Independent written-proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-galvin-hajnal-repeated-pair-partition/REVIEW.md)
-- source:
--   Paul Erdős, Fred Galvin and András Hajnal, On set-systems having large chromatic number and not containing prescribed subsystems (1975), Problem 8/D and Diagram 5, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=49

import Definitions.hex_02.hex_42.Def_Prove2MeEGHIndependence

open Prove2MeEGHIndependence

theorem Prove2MeEGHIndependence.repeated_pair_independent :
    independentRelativeToZFC repeatedPairCounterexample := by sorry
