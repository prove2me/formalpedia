-- Prove2me | Theorems.hex_7a.hex_60.Thm_GlobalTheory_ColKer_conj_frame
-- name    : GlobalTheory.ColKer.conj_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:05:49.313832+00:00
-- url     : https://prove2.me/theorems/7a60668d-08a8-5dad-af69-93476cffcb5e
-- title:
--   Col Ker: conj frame
-- statement:
--   The Col Ker construction uses the conj frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnArrowKernelRealEqDetCharMulFockKernel.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnArrowKernelRealEqDetCharMulFockKernel.lean#L58-L65

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
import Definitions.hex_45.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousReGLSymm
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfOfMulFinOf
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrChInv
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockFrameChangeLastColumnDefinitePair
import Definitions.hex_84.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridCharactersArchExponentsGapGtRank
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnArrowKernelRealEqDetCharMulFockKernel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_74.hex_41.Thm_GlobalTheory_VolPairExists_conj_frame
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.DefStep
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsOpenCompactLevel)
open scoped ComplexOrder Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FockFrameChange GlobalTheory.FockReal
noncomputable section
open GlobalTheory GlobalTheory.ColKer
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}

theorem GlobalTheory.ColKer.conj_frame {n : ℕ} (O F c : GL (Fin n) ℂ) :
    ((O : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (F : Matrix (Fin n) (Fin n) ℂ)) *
      ((F⁻¹ * c * F : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((O : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (F : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
        (O : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (c : Matrix (Fin n) (Fin n) ℂ) * (O : Matrix (Fin n) (Fin n) ℂ) := by sorry
