-- Prove2me | Theorems.hex_4a.hex_72.Thm_P07BlockDecomposition
-- name    : P07BlockDecomposition
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-17T01:56:33.162157+00:00
-- url     : https://prove2.me/theorems/4a72a00b-478e-5047-a949-b14a1023afc1
-- title:
--   Bigraded multiplication rank splits into nine compressed block ranks
-- statement:
--   For a pure bidegree (2,2) quartic in the square-zero algebra on two groups of four variables over F₂, the rank of its multiplication map equals the sum of the ranks of its nine input-bidegree blocks. Each such block has the same rank as its restriction to the bidegrees that can support nonzero entries. This is a structural lemma about this specified finite model; it is not an Extended Frege lower bound.
--
--   This structural block decomposition is used in the already published [pure (2,2) multiplication-rank classification](p2m:theorem/6bef622f-c4ca-590a-a200-b2547a6401aa); it is stated separately as a reusable lemma.
-- source:
--   https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T132030Z.jsonl

import Definitions.hex_46.hex_1c.Def_P07BlockCore

theorem P07BlockDecomposition :
  (∀ f : P07BlockBridge.Support → ZMod 2, P07BlockBridge.Pure22 f →
    (P07BlockBridge.multiplication f).rank = Finset.univ.sum (fun g : Fin 3 × Fin 3 => (P07RankUpper.block f g).rank)) ∧
  (∀ f : P07BlockBridge.Support → ZMod 2, P07BlockBridge.Pure22 f → ∀ g : Fin 3 × Fin 3,
    (P07RankUpper.block f g).rank = (P07SupportRank.compressedBlock f g).rank) := by sorry
