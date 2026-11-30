-- Prove2me | Theorems.hex_74.hex_c9.Thm_Formalism_NOK_nok_all
-- name    : Formalism.NOK.nok_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:52.966377+00:00
-- url     : https://prove2.me/theorems/74c94f40-9f3f-409b-b6f3-b26029450a50
-- title:
--   NOK: nok all
-- statement:
--   The NOK construction uses the nok all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/NokLemmaCVal.lean#L18-L25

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

theorem Formalism.NOK.nok_all :
    PowContent ∧ SigNum ∧ RelCoeff ∧ RelVanish ∧ Rel1 ∧ Rel2 ∧ PhiIterX ∧ PsIdeal ∧ DelVal ∧
    DSat ∧ DUDeg ∧ LemmaCVal ∧ ExpNonzero ∧ KapBound ∧ WCycle ∧ WThin ∧ WCut ∧ SigBound ∧
    ETotal ∧ CjExist ∧ GapPure1 ∧ GapPure2 ∧ ExponentSumIdentity ∧ SlopeNum := by sorry
