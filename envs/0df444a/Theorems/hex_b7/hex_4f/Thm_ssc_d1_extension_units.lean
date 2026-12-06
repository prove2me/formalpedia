-- Prove2me | Theorems.hex_b7.hex_4f.Thm_ssc_d1_extension_units
-- name    : ssc_d1_extension_units
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:28.238026+00:00
-- url     : https://prove2.me/theorems/b74f076f-3657-5747-8f26-e6efc910432b
-- title:
--   Unit lifting in the actual finite-precision extension ring
-- statement:
--   In the monic-polynomial quotient at precision p+1, a polynomial whose reduction is coprime to the reduced defining polynomial gives a unit. Lifting a Bezout equation leaves a multiple of two, nilpotent in at most p+1 powers.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, units at finite precision. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_units (p : ℕ) (f b : Polynomial (Ssc.D1.Scalars p))
    (coprime : IsCoprime (b.map (Ssc.D1.reduction p)) (f.map (Ssc.D1.reduction p))) :
    IsUnit (AdjoinRoot.mk f b) := by sorry
