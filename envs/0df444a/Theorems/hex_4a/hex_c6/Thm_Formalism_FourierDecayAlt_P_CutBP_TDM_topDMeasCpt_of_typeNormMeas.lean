-- Prove2me | Theorems.hex_4a.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_topDMeasCpt_of_typeNormMeas
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.topDMeasCpt_of_typeNormMeas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:00:39.828803+00:00
-- url     : https://prove2.me/theorems/4ac6e700-18af-5db8-83d0-8c9b63d7e721
-- title:
--   TDM: top DMeas Cpt of type Norm Meas
-- statement:
--   The TDM construction uses the top DMeas Cpt of type Norm Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMAll.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMAll.lean#L7-L8

import Definitions.hex_72.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMSE
import Definitions.hex_b4.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMVV
import Definitions.hex_b6.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMDop
import Definitions.hex_9a.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.topDMeasCpt_of_typeNormMeas (h : TypeNormMeas) : TopDMeasCpt := by sorry
