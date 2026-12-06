-- Prove2me | Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
-- name    : ssc_d1_grid_fraction
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.477491+00:00
-- url     : https://prove2.me/theorems/7a03f0eb-f92a-51bd-b217-bc60ce3e69bd
-- title:
--   A shared denominator for all bounded integer ratios
-- statement:
--   If the numerator and denominator have absolute value at most N, the reduced denominator divides N factorial and the absolute value of their ratio is at most N.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, finite-grid fractions. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

theorem ssc_d1_grid_fraction (N : ℕ) (n v : ℤ) (hn : n.natAbs≤N) (hv : v.natAbs≤N) :
    (((n:ℚ)/(v:ℚ)).den ∣ N.factorial) ∧ |(n:ℚ)/(v:ℚ)| ≤ N := by sorry
