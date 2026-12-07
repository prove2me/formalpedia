-- Prove2me | Theorems.hex_b9.hex_96.Thm_GlobalTheory_RealLift_LieSecondPf_lieSecond_of_lieScalar
-- name    : GlobalTheory.RealLift.LieSecondPf.lieSecond_of_lieScalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:59:15.508757+00:00
-- url     : https://prove2.me/theorems/b996961f-d828-50da-9be7-c5a976553996
-- title:
--   Lie Second Pf: lie Second of lie Scalar
-- statement:
--   The Lie Second Pf construction uses the lie Second of lie Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSecondOfPrints.lean#L20-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSecondOfPrints.lean#L20-L61

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_06.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceFrameOfFrameStatement
import Definitions.hex_bb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledFockVacuumEqSmulVacuumMulConjStatement
import Definitions.hex_ff.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalIntegralInvariantFormDiagonalLagrangianStatement
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodConstantPolynomialsNeZeroStatement
import Definitions.hex_8f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSchwartzIntegralMulStarNeZeroStatement
import Definitions.hex_a7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceSplittingConstantHalfRealPlacesStatement
import Definitions.hex_5d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceSplittingConstantEqDoubledSpaceStatement
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrints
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

theorem GlobalTheory.RealLift.LieSecondPf.lieSecond_of_lieScalar : GlobalTheory.FunPr.Hypotheses₂ → DerEx → FockEx → VacLine → LieScalar → LieSecond := by sorry
