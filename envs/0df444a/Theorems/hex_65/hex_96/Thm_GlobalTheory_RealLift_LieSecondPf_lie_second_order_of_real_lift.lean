-- Prove2me | Theorems.hex_65.hex_96.Thm_GlobalTheory_RealLift_LieSecondPf_lie_second_order_of_real_lift
-- name    : GlobalTheory.RealLift.LieSecondPf.lie_second_order_of_real_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:37:07.950488+00:00
-- url     : https://prove2.me/theorems/659653a0-1312-5373-9f24-63ae7595a35d
-- title:
--   Lie Second Pf: lie second order of real lift
-- statement:
--   The Lie Second Pf construction uses the lie second order of real lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/LieSecondOrderOfRealLift.lean#L11-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/LieSecondOrderOfRealLift.lean#L11-L52

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrints
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_23.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrintsStatement
import Definitions.hex_75.hex_2e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_LieSecondOrderOfRealLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.LieSecondPf

theorem GlobalTheory.RealLift.LieSecondPf.lie_second_order_of_real_lift : _root_.GlobalTheory.FunPr.ThetaLocalInputs → DerEx → FockEx → VacLine → LieScalar → LieSecond := by sorry
