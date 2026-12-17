-- Prove2me | Theorems.hex_8f.hex_24.Thm_GlobalTheory_PartFlat_idem_mul_of_subset
-- name    : GlobalTheory.PartFlat.idem_mul_of_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:27:04.002107+00:00
-- url     : https://prove2.me/theorems/8f245935-dc97-5f2b-acab-fc191d2e4147
-- title:
--   Part Flat: idem mul of subset
-- statement:
--   The Part Flat construction uses the idem mul of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatVectorEqUnitSmulCentralTranslatePlacePart.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatVectorEqUnitSmulCentralTranslatePlacePart.lean#L38-L42

import Mathlib
import Definitions.hex_2c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppAtMul
import Definitions.hex_5f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSplittingCharacterUnitOffPlaces
import Definitions.hex_9d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralUniformiserActsByDilationTameKernel
import Definitions.hex_5b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelVectorUnitMulDilatedFlat
import Definitions.hex_d0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepCentralActsByDilationUnit
import Definitions.hex_73.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVector
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Definitions.hex_a1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSumStatement
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBaseStatement
import Definitions.hex_00.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixedStatement
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarDilationElementSupportDetPullbackStatement
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjHalfCosetRepsScalarDilationStatement
import Definitions.hex_6b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumHeisenbergTranslatesBaseVectorEqCardSmulStatement
import Definitions.hex_06.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterConjHalfIdeleEqProdLocalStatement
import Definitions.hex_45.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilatedFlatDatumIsSBHalfTameKernelStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftDatumConjugateHalfFiniteFourierSumStatement
import Definitions.hex_37.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatVectorEqUnitSmulCentralTranslatePlacePart
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory.BigOn.Exp.TupLe.Swap
open GlobalTheory GlobalTheory.PartFlat
open GlobalTheory.BaseCmp GlobalTheory.OnCmp Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas

theorem GlobalTheory.PartFlat.idem_mul_of_subset {D : D7} {P Q : Finset (Pl D.host.E)} (hQ : SplitSet Q) (h : P ⊆ Q) : idem Q * idem P = idem P := by sorry
