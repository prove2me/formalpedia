-- Prove2me | Theorems.hex_a4.hex_a5.Thm_P07MiddleRank
-- name    : P07MiddleRank
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T02:31:49.347182+00:00
-- url     : https://prove2.me/theorems/a4a599d7-cd16-5b04-b751-16b0cd5facb6
-- title:
--   The middle multiplication-block rank equals its explicit coefficient-grid rank
-- statement:
--   For the displayed eight-variable square-zero multiplication model, if the quartic coefficients on complementary pairs agree with the two-word grid encoding, the rank of the compressed (1,1) input-bidegree multiplication block is exactly the rank of the explicit middle grid. This is a bridge for the specified encoding, not a numerical spectrum or an Extended Frege lower bound. The [pure (2,2) multiplication-rank spectrum](https://prove2.me/theorems/6bef622f-c4ca-590a-a200-b2547a6401aa) was published earlier; this entry isolates its structural bridge for reuse.
-- source:
--   P07 model research record, 2026-12-05; reconstructed coordinate bridge.

import Definitions.hex_da.hex_ab.Def_P07BridgeData

theorem P07MiddleRank (f : P07BlockBridge.Support → ZMod 2) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (P07CoefficientBridge.codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (P07SupportRank.compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s := by sorry
