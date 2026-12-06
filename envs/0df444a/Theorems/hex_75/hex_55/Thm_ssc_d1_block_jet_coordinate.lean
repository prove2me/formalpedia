-- Prove2me | Theorems.hex_75.hex_55.Thm_ssc_d1_block_jet_coordinate
-- name    : ssc_d1_block_jet_coordinate
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:03.86159+00:00
-- url     : https://prove2.me/theorems/7555875b-5565-5fae-9f3e-5a9815750903
-- title:
--   Reading an interpolated jet from the array list
-- statement:
--   A requested outer and inner coefficient of an interpolated jet is obtained by indexing its list of dense blocks. An order beyond the end of the list gives zero.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, dense coefficient lookup. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_15.hex_fe.Def_SscArrayTree

theorem ssc_d1_block_jet_coordinate {f : Polynomial ℤ} (mon : f.Monic) (d k p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (xs : List (Ssc.D1.SampleBlock d k p)) (b : ℕ) (j : Fin (k+1)) (i : Fin (d+1)) :
    Ssc.D1.towerCoordinate (mon.map _) (k+1) ((Ssc.D1.RingCode.readPolynomial (Ssc.D1.RingCode.decodeTower f p) xs).coeff b) j.val i.val =
      (xs[b]?.map (fun x => (x.get j).get i)).getD 0 := by sorry
