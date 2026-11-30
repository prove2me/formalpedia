-- Prove2me | Theorems.hex_91.hex_ee.Thm_Formalism_NOK_nok_gauss
-- name    : Formalism.NOK.nok_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:03.920782+00:00
-- url     : https://prove2.me/theorems/91eecfcf-d00f-5a96-a377-6da4c68293d0
-- title:
--   NOK: nok gauss
-- statement:
--   The NOK construction uses the nok gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L27-L28

import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Definitions.hex_06.hex_79.Def_Formalism_GaussValuationBounds_GaussValueContraction_KapBoundProof
import Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.nok_gauss : GaussMul ∧ GaussAdd ∧ GaussC ∧ GaussUnit ∧ GaussEis := by sorry
