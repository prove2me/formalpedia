-- Prove2me | Theorems.hex_4e.hex_cb.Thm_P2M_GlobalTheory_ArchSchB_evI_neg__d13b1f0d0ba5
-- name    : P2M_GlobalTheory_ArchSchB_evI_neg__d13b1f0d0ba5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:00:35.532835+00:00
-- url     : https://prove2.me/theorems/4ecbcded-f05c-55be-b246-f29dbd391d41
-- title:
--   P2 M Global Theory Arch Sch B ev I neg  d13b1f0d0ba5: P2 M Global Theory Arch Sch B ev I neg  d13b1f0d0ba5
-- statement:
--   The P2 M Global Theory Arch Sch B ev I neg  d13b1f0d0ba5 construction uses the P2 M Global Theory Arch Sch B ev I neg  d13b1f0d0ba5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianIntersect.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedLagrangianIntersect.lean#L94-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtVecMulVecRight
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianSetAdditiveSubgroup
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_86.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZero
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceOrth
import Definitions.hex_ed.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumThreeComm
import Definitions.hex_2b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqTrace
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedMatrixDecompositionStatement
import Definitions.hex_9a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticPairingAdaptedFormulaStatement
import Definitions.hex_cc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedPairingStatement
import Definitions.hex_aa.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedPairingSecondStatement
import Definitions.hex_16.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianIntersect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch GlobalTheory.ArchSchB
noncomputable section
open GlobalTheory GlobalTheory.ArchSchB
open GlobalTheory.ArchSchB.CoisoS

theorem P2M_GlobalTheory_ArchSchB_evI_neg__d13b1f0d0ba5 {F : Type} [Field F] [NumberField F] (a : AF F) : evI F (-a) = -evI F a := by sorry

alias «GlobalTheory».«ArchSchB».«evI_neg'» := P2M_GlobalTheory_ArchSchB_evI_neg__d13b1f0d0ba5
