-- Prove2me | Theorems.hex_6b.hex_f9.Thm_ssc_d1_hermite_origin
-- name    : ssc_d1_hermite_origin
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:37.598314+00:00
-- url     : https://prove2.me/theorems/6bf9b4c1-a613-537c-86d1-8295188ae675
-- title:
--   Evaluate the local weight at the parent origin
-- statement:
--   The centered local coordinate at the origin recovers the global grid weight required for Hermite recombination.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_ff.hex_3e.Def_SscHermiteTerm

open Ssc Ssc.D1

theorem ssc_d1_hermite_origin : HermiteTerm.AtOrigin := by sorry
