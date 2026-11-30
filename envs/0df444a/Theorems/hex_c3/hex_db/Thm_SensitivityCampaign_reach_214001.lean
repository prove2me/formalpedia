-- Prove2me | Theorems.hex_c3.hex_db.Thm_SensitivityCampaign_reach_214001
-- name    : SensitivityCampaign.reach_214001
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T07:06:21.744221+00:00
-- url     : https://prove2.me/theorems/c3db93f6-f6fe-4805-964d-20d67c1e1ddb
-- title:
--   Separation exponent at least $2.14001$
-- statement:
--   For every real $\varepsilon>0$ and natural $S\ge 2$, there is a total Boolean function $f$ with $s(f)\ge S$ and $bs(f)\ge s(f)^{2.14001-\varepsilon}$.
-- source:
--   The 401-group construction in A 2.14 separation between block sensitivity and sensitivity, shorter construction. The gate recipes originate in the 2.13981 Prove2Me entry https://prove2.me/theorems/735f6c78-5b75-4a99-ac8d-7de72c3b0046.

import Definitions.hex_03.hex_e4.Def_SensitivityCampaign

theorem SensitivityCampaign.reach_214001 :
    SensitivityCampaign.AchievesExponent (2.14001 : ℝ) := by sorry
