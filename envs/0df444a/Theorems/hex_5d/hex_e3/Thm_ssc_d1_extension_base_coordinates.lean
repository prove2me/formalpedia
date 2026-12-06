-- Prove2me | Theorems.hex_5d.hex_e3.Thm_ssc_d1_extension_base_coordinates
-- name    : ssc_d1_extension_base_coordinates
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.929511+00:00
-- url     : https://prove2.me/theorems/5de33d14-9f55-5b3a-902e-9c50c0dd7f40
-- title:
--   Recovery of base coordinates from the truncated extension
-- statement:
--   Every coefficient of an input polynomial below the truncation order is recovered exactly by taking the relevant outer coefficient and its constant scalar coordinate in canonical polynomial representatives.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.7, base-coordinate extraction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_base_coordinates {R : Type} [CommRing R] [Nontrivial R] (f : Polynomial R) (mon : f.Monic)
    (positive : 0 < f.natDegree) (ell : ℕ) (P : Polynomial R) (j : ℕ) (hj : j < ell) :
    Ssc.D1.baseCoordinate mon ell (Ssc.D1.intoTower f ell P) j = P.coeff j := by sorry
