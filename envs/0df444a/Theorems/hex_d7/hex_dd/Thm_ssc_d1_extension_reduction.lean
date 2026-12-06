-- Prove2me | Theorems.hex_d7.hex_dd.Thm_ssc_d1_extension_reduction
-- name    : ssc_d1_extension_reduction
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:31.893621+00:00
-- url     : https://prove2.me/theorems/d7dda948-be79-52f1-922d-62ed4c8920dd
-- title:
--   Coefficientwise base change in the two-level extension
-- statement:
--   Mapping coefficients in both monic quotients preserves every coordinate of the canonical representative. Both extension variables are fixed.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, precision changes. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_reduction {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (f : Polynomial R) (g : Polynomial S) (eqn : f.map h=g) (mon : f.Monic) (ell : ℕ)
    (x : Ssc.D1.CoefficientTower f ell) (j i : ℕ) :
    Ssc.D1.towerCoordinate (eqn ▸ mon.map h) ell (Ssc.D1.mapTower h f g eqn ell x) j i =
      h (Ssc.D1.towerCoordinate mon ell x j i) := by sorry
