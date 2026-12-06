-- Prove2me | Theorems.hex_9d.hex_34.Thm_ssc_d1_grid_shells
-- name    : ssc_d1_grid_shells
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:50.431766+00:00
-- url     : https://prove2.me/theorems/9d34c3c6-e016-510a-89c9-12089685ee4e
-- title:
--   Exact size of every nonzero two-adic level
-- statement:
--   Among the nonzero residues modulo 2^(a+1), exactly 2^(a-j) have two-adic valuation j for each j at most a.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, dyadic valuation levels. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_44.hex_b0.Def_SscDyadic

theorem ssc_d1_grid_shells (a j : ℕ) (hj : j ≤ a) : (Ssc.D1.gridShell a j).card = 2^(a-j) := by sorry
