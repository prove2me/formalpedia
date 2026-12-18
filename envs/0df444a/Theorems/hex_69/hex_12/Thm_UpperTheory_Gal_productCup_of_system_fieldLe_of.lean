-- Prove2me | Theorems.hex_69.hex_12.Thm_UpperTheory_Gal_productCup_of_system_fieldLe_of
-- name    : UpperTheory.Gal.productCup_of_system.fieldLe_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:07:11.403224+00:00
-- url     : https://prove2.me/theorems/691284b9-cac0-5b9c-9d21-3f6fb633f3d0
-- title:
--   product Cup of system: field Le of
-- statement:
--   The product Cup of system construction uses the field Le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PFieldLe.lean#L216-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PFieldLe.lean#L216-L336

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_bc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraClosurePropertiesStatement
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaurentConstantTermFormFunctionFieldStatement
import Definitions.hex_9d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTopDegreeCoefficientFormAndEqOnTopFormsStatement
import Definitions.hex_43.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PFieldLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 GlobalTheory.W1.Lef UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.fieldLe_of :
    ZFam → ZEx → ZId → PrB → YMain → GMap → LCupRel → EdgeB → TrTop → ResidueOfTraceIsFiberSum → TrLin → SysBasic → RYBasic → OmLoc → FieldLe := by sorry
