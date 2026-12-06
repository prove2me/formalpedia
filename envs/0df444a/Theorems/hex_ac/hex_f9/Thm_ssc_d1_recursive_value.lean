-- Prove2me | Theorems.hex_ac.hex_f9.Thm_ssc_d1_recursive_value
-- name    : ssc_d1_recursive_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:39.149803+00:00
-- url     : https://prove2.me/theorems/acf9ab2b-dbcc-5f95-8b33-701d2e20b473
-- title:
--   Correctness of the edge-decreasing recursive contraction at every depth
-- statement:
--   For any schedule of valid placements, the depth-first weighted recursion and finite-ring interpolation return exactly the reduction of the input contraction. Direct summation is used at leaves, and all recursive calls strictly decrease the edge count.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, recursive contraction algorithm. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_b1.hex_0d.Def_SscRecursion

theorem ssc_d1_recursive_value {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (ell : ℕ) (hell : 0<ell)
    (schedule : ℕ → (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) → Option (Ssc.D1.CallPlacement G))
    (depth : ℕ) (G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f ell)) (p : ℕ) :
    Ssc.D1.evaluateTree mon ell schedule depth G p=Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell G.value := by sorry
