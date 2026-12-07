-- Prove2me | Theorems.hex_4c.hex_04.Thm_P2M_GlobalTheory_RealLift_DConst_Jm_diag__8e7249fb503b
-- name    : P2M_GlobalTheory_RealLift_DConst_Jm_diag__8e7249fb503b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:50.917666+00:00
-- url     : https://prove2.me/theorems/4c04bfb2-698f-53a4-ad3d-4ef9b79558c1
-- title:
--   P2 M Global Theory Real Lift DConst Jm diag  8e7249fb503b: P2 M Global Theory Real Lift DConst Jm diag  8e7249fb503b
-- statement:
--   The P2 M Global Theory Real Lift DConst Jm diag  8e7249fb503b construction uses the P2 M Global Theory Real Lift DConst Jm diag  8e7249fb503b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceSplittingConstantHalfRealPlaces.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceSplittingConstantHalfRealPlaces.lean#L18-L22

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_6c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralCircleOneParameterUnitaryRealPlaceStatement
import Definitions.hex_64.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExtensionAdelesEqOneOfMulConjEqOneStatement
import Definitions.hex_7f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2DiagonalOne
import Definitions.hex_e5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponent
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchimedeanPairNegativeSymplecticPairing
import Definitions.hex_67.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceSplittingConstantHalfRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.DConst

theorem P2M_GlobalTheory_RealLift_DConst_Jm_diag__8e7249fb503b (p q : ℕ) :
    Jm p q = Matrix.diagonal (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1)) := by sorry

alias «GlobalTheory».«RealLift».«DConst».«Jm_diag'» := P2M_GlobalTheory_RealLift_DConst_Jm_diag__8e7249fb503b
