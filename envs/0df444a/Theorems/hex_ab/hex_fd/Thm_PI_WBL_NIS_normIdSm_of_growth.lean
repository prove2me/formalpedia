-- Prove2me | Theorems.hex_ab.hex_fd.Thm_PI_WBL_NIS_normIdSm_of_growth
-- name    : PI.WBL.NIS.normIdSm_of_growth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:05:54.12695+00:00
-- url     : https://prove2.me/theorems/abfdd325-c4e2-5830-9cb7-7d54c3272282
-- title:
--   NIS: norm Id Sm of growth
-- statement:
--   The NIS construction uses the norm Id Sm of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdFixM.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/SchurDecayBounds/NormIdFixM.lean#L10-L11

import Definitions.hex_c8.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdFix
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Definitions.hex_03.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdFixM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.WBL PI.WBL.NIS

theorem PI.WBL.NIS.normIdSm_of_growth (hGS : Formalism.FourierDecayAlt.ThreeDimData.GrowthS) (hGG : Formalism.FourierDecayAlt.ThreeDimData.GrowthG) : Formalism.FourierDecayAlt.ThreeDimData.NormIdSm := by sorry
