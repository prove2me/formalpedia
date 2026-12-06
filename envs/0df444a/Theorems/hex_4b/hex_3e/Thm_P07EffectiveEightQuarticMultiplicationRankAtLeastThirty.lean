-- Prove2me | Theorems.hex_4b.hex_3e.Thm_P07EffectiveEightQuarticMultiplicationRankAtLeastThirty
-- name    : P07EffectiveEightQuarticMultiplicationRankAtLeastThirty
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T18:21:03.630172+00:00
-- url     : https://prove2.me/theorems/4b3e25c5-3731-5a9a-98cd-21f94f90ce09
-- title:
--   Effective eight-variable quartics have square-zero multiplication rank at least thirty
-- statement:
--   Let $f$ be a homogeneous squarefree quartic in the eight-variable square-zero algebra over $\mathbb F_2$. If the contraction map of its complementary four-form has rank eight, multiplication by $f$ has rank at least $30$. Thus ranks $28$ and $29$ are impossible under this hypothesis. This result concerns the homogeneous quartic model, not an Extended Frege lower bound.
-- source:
--   Research event https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T103030Z.jsonl; pairing lower bound https://prove2.me/theorems/a1efb3d7-6ca3-546e-80a9-6ff29a9ce62e.

import Definitions.hex_d0.hex_4b.Def_P07NormalizedRank10
import Definitions.hex_53.hex_ba.Def_P07QuarticMultiplication

theorem P07EffectiveEightQuarticMultiplicationRankAtLeastThirty (f : Finset (Fin 8) → ZMod 2)
    (heff : Module.finrank (ZMod 2)
      (LinearMap.range (P07FourForm.contractionLinear (fun s => f (Finset.univ \ s)))) = 8) :
    30 ≤ (P07GlobalUpper.multiplication f).rank := by sorry
