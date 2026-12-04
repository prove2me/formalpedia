-- Prove2me | Theorems.hex_d7.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMK_coreN_of
-- name    : Formalism.FourierDecayAlt.P.CutMK.coreN_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:54:42.334466+00:00
-- url     : https://prove2.me/theorems/d7e9c10a-986d-5394-bcd5-bafa8ce1ab21
-- title:
--   Cut MK: core N of
-- statement:
--   The Cut MK construction uses the core N of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMK2.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMK2.lean#L113-L124

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMK

theorem Formalism.FourierDecayAlt.P.CutMK.coreN_of (hR : RightAvg) (hL : LeftAvg) : CoreN := by sorry
