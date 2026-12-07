-- Prove2me | Theorems.hex_53.hex_36.Thm_GlobalTheory_KernelHalfS_log_nu_leS
-- name    : GlobalTheory.KernelHalfS.log_nu_leS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:11.74148+00:00
-- url     : https://prove2.me/theorems/5336a807-5060-591c-86a4-68fcc0af8fc3
-- title:
--   Kernel Half S: log nu le S
-- statement:
--   The Kernel Half S construction uses the log nu le S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelHalfChainNumbersAnyLevelPrime.lean#L63-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelHalfChainNumbersAnyLevelPrime.lean#L63-L100

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeWordLocalConstants
import Definitions.hex_fc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormsMatrixStepsCoupledFactorBoundedAnyLevelPrimStatement
import Definitions.hex_ce.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardOrbitsLeExp
import Definitions.hex_a7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardMatrixStepIndicesLeExpStatement
import Definitions.hex_39.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NcardYbSetLe
import Definitions.hex_ef.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightSequenceGuards
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Definitions.hex_59.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuumStatement
import Definitions.hex_01.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberFieldStatement
import Definitions.hex_84.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNormBoundAbsoluteConstantStatement
import Definitions.hex_dc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyPeriodLatticePropertiesHoldStatement
import Definitions.hex_89.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaRefinementProofStatement
import Definitions.hex_3e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogPeriodChowlaSelbergStatement
import Definitions.hex_7f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldContainingCoefficientDataStatement
import Definitions.hex_9f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelHalfChainNumbersAnyLevelPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open scoped ComplexOrder
open GlobalTheory GlobalTheory.KernelHalfS
open GlobalTheory.ColNorms GlobalTheory.ColNorms.NumMean GlobalTheory.KernelHalf

theorem GlobalTheory.KernelHalfS.log_nu_leS (CY : ℝ) (N : NumDatum) (δ : Code N) (hS : GlobalTheory.Core.Ht2.SizeRowsS CY N δ) {i : ℕ} (hi : i < N.R.m) (z : RPl N.R) :
    Real.log (2 * ((N.nuAbs δ (i + 1) z : ℚ) : ℝ) + 2) ≤ 5 * N.sc.L := by sorry
