-- Prove2me | Theorems.hex_82.hex_ce.Thm_ssc_d1_finite_tree
-- name    : ssc_d1_finite_tree
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:37.796325+00:00
-- url     : https://prove2.me/theorems/82ce2712-bf23-57d9-83c7-ab71b4e6755b
-- title:
--   The computed schedule and enumerated leaves return the true contraction
-- statement:
--   Every call of the finite-precision recursion computes the canonical contraction array, with the incidence-computed plan at internal nodes and explicit enumeration of vertex-entry products at leaves.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recursive computation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5c.hex_34.Def_SscFiniteTree

theorem ssc_d1_finite_tree {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v)))
    (s depth : ℕ) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (p : ℕ) (hp : 0<p) :
    Ssc.D1.finiteTree mon d k low s depth G p =
      Ssc.D1.RingCode.encodeTower d k mon p (Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f (k+1) G.value) := by sorry
