-- Prove2me | Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P5_thmPActualOfAnalytic
-- name    : Formalism.FourierDecayAlt.P5.thmPActualOfAnalytic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:10.363457+00:00
-- url     : https://prove2.me/theorems/bd8d32ef-c8b7-56f5-bb8e-c94025cc1a2f
-- title:
--   P5: thm PActual Of Analytic
-- statement:
--   The P5 construction uses the thm PActual Of Analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmPActualOfAnalytic.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThmPActualOfAnalytic.lean#L9-L10

import Definitions.hex_b0.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SfiniteOfIsHaarOn
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_15.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThmPActualOfAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P5.thmPActualOfAnalytic (hE : HerAnalyticEAll) : ThmPActual := by sorry
