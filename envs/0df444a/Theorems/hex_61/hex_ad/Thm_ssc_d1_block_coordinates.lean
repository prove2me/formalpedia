-- Prove2me | Theorems.hex_61.hex_ad.Thm_ssc_d1_block_coordinates
-- name    : ssc_d1_block_coordinates
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:03.274332+00:00
-- url     : https://prove2.me/theorems/61ad9b0e-9f5f-5983-9b6a-20f2d1f70a18
-- title:
--   A coefficient can be read directly from one dense block
-- statement:
--   For positive precision, each outer and inner coordinate of the decoded tower element is exactly the entry at those two indices in its dense coefficient array.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, data representation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_15.hex_fe.Def_SscArrayTree

theorem ssc_d1_block_coordinates {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (x : Ssc.D1.SampleBlock d k p) (j : Fin (k+1)) (i : Fin (d+1)) :
    Ssc.D1.towerCoordinate (mon.map _) (k+1) (Ssc.D1.RingCode.decodeTower f p x) j.val i.val=(x.get j).get i := by sorry
