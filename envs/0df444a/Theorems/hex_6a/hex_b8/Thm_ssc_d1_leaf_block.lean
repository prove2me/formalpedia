-- Prove2me | Theorems.hex_6a.hex_b8.Thm_ssc_d1_leaf_block
-- name    : ssc_d1_leaf_block
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:38.356592+00:00
-- url     : https://prove2.me/theorems/6ab808cd-c96c-5c67-9209-4aefe57e2254
-- title:
--   A streaming leaf returns the canonical dense array
-- statement:
--   The finite-precision leaf routine computes the true contraction in every coordinate from the individual vertex entry arrays. It requires no call to a whole-graph contraction oracle.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, leaf computation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5c.hex_34.Def_SscFiniteTree

theorem ssc_d1_leaf_block {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p)))
    (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) : Ssc.D1.leafBlock mon d k p low G =
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by sorry
