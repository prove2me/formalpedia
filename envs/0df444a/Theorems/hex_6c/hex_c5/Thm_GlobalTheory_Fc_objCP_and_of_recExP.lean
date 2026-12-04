-- Prove2me | Theorems.hex_6c.hex_c5.Thm_GlobalTheory_Fc_objCP_and_of_recExP
-- name    : GlobalTheory.Fc.objCP_and_of_recExP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:45:40.776241+00:00
-- url     : https://prove2.me/theorems/6cc527af-9703-5102-8989-3bf255c76433
-- title:
--   Fc: obj CP and of rec Ex P
-- statement:
--   The Fc construction uses the obj CP and of rec Ex P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsObjectsOfAdmissibleTwistDatum.lean#L70-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsObjectsOfAdmissibleTwistDatum.lean#L70-L119

import Mathlib
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ObjCOfRecExObjO
import Definitions.hex_54.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatum
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_c8.Thm_Formalism_MainNotions_Pk_EvD_and
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_8b.hex_bf.Thm_GlobalTheory_Fc_EvP_and
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_Fc_ParEv_and
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_Fc_RowE_and
import Theorems.hex_00.hex_83.Thm_GlobalTheory_Fc_Row_and

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
open GlobalTheory GlobalTheory.Fc
open GlobalTheory.EX.DC GlobalTheory.EX.OB.Bridge

theorem GlobalTheory.Fc.objCP_and_of_recExP (QO : Par → ∀ D : D7, Obj D → Prop) (hLP : LevelPrime) (hRec : RecExP QO) :
    ObjCP (fun κ => (ptO (QO κ)).and (TamePt.and (MinkPt.and TwPt))) := by sorry
