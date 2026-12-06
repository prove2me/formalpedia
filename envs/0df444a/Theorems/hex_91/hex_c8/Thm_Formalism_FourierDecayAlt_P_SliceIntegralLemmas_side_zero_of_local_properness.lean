-- Prove2me | Theorems.hex_91.hex_c8.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_side_zero_of_local_properness
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.side_zero_of_local_properness
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:27:49.553693+00:00
-- url     : https://prove2.me/theorems/91c89c78-4abc-579c-a50f-eb7855a4956c
-- title:
--   Slice Integral Lemmas: side zero of local properness
-- statement:
--   The Slice Integral Lemmas construction uses the side zero of local properness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SideZeroOfLocalProperness.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SideZeroOfLocalProperness.lean#L9-L10

import Definitions.hex_66.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Side0PosOf
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
import Definitions.hex_7e.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperDomP
import Definitions.hex_cb.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SideZeroOfLocalProperness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.side_zero_of_local_properness (hPr : ProperLeftVariablesDomain) : CutHB.Side0 := by sorry
