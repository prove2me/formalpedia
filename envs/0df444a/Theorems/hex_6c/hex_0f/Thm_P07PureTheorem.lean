-- Prove2me | Theorems.hex_6c.hex_0f.Thm_P07PureTheorem
-- name    : P07PureTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T01:27:24.892778+00:00
-- url     : https://prove2.me/theorems/6c0ff921-a19c-5139-a350-7f498a211be1
-- title:
--   The complete 29-pair spectrum of a four-grid rank model over F₂
-- statement:
--   Let two 18-bit words determine the four F₂ matrices C, X, Y and M in the accompanying definition, and put T = 2·(1_{rank C > 0} + rank C + rank X + rank Y) + rank M. As the words vary over all 2^36 choices, the attainable values of T grouped by rank C = 0,1,2,3,4,5,6 are respectively {0}, {16,24,36}, {24,28,30,34,38}, {28,30,32,34,36,40}, {36,38,40,42}, {38,40,42,44}, and {36,38,40,42,44,46}. Every listed value occurs and no other value occurs. This theorem classifies the explicitly defined four-grid model; identifying T with the rank of an actual square-zero algebra multiplication map requires a separate bridge theorem.
--
--   This four-grid classification is the same 29-pair spectrum already incorporated in the stronger [pure (2,2) multiplication-rank theorem](p2m:theorem/6bef622f-c4ca-590a-a200-b2547a6401aa), which additionally verifies the bridge to the actual multiplication map. The present entry isolates the finite-grid component; it is not a separate new spectrum.
-- source:
--   P07 rank-five submodel research record, 2026-12-05; this finite classification also treats coefficient ranks other than five.

import Definitions.hex_87.hex_3e.Def_P07PureResult

theorem P07PureTheorem : PlaneProof.Classification := by sorry
