-- Prove2me | Theorems.hex_5f.hex_c8.Thm_GlobalTheory_KernelHalfS_kerSide_of_meansS
-- name    : GlobalTheory.KernelHalfS.kerSide_of_meansS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:27.164409+00:00
-- url     : https://prove2.me/theorems/5fc82a0b-e0a5-599b-8c5f-a954bc51f83b
-- title:
--   Kernel Half S: ker Side of means S
-- statement:
--   The Kernel Half S construction uses the ker Side of means S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelHalfChainNumbersAnyLevelPrime.lean#L104-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelHalfChainNumbersAnyLevelPrime.lean#L104-L215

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
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.KernelHalfS.kerSide_of_meansS {J Emb α : Type} [Fintype J] [Fintype Emb] [Fintype α] (N : NumDatum) (δ : Code N) (T : ℕ) (hT : 2 ≤ T)
    (CY : ℝ) (hS : GlobalTheory.Core.Ht2.SizeRowsS CY N δ) (eJ : J ≃ Fin N.R.m) (R : RecNums J (RPl N.R)) (hR : Reads N eJ δ T R)
    (CK E Ct d : ℝ) (hCK : 0 ≤ CK) (hE : 0 ≤ E) (hCt : 0 ≤ Ct)
    (wt : Emb → α → ℝ) (h1 : ∀ v, ∑ a, wt v a = 1) (hmean : ∀ a, (∑ v, wt v a) / (Fintype.card Emb : ℝ) = 1 / d)
    (lo : α → RPl N.R → ℝ) (lt : α → ℝ) (hlo : ∀ z, (∑ a, lo a z) / d = N.logOm)
    (hlt : (∑ a, lt a) / d ≤ Ct * N.R.f * (2 * N.sc.L))
    (h n : ℕ → ℕ) (hh : ∀ l ≤ N.R.m, (h l : ℝ) ≤ Real.exp (E * errUnit N T))
    (hn : ∀ l ≤ N.R.m, (n l : ℝ) ≤ Real.exp (E * errUnit N T))
    (P : (J → Emb → ℝ) → Prop)
    (hP : ∀ t : J → Emb → ℝ, (∀ l v, t l v = ∑ a, wt v a * kernelBound_sq N δ T CK ((eJ l).1 + 1) (lo a)
        ((N.R.N (eJ l).1 : ℝ) * (N.R.N ((eJ l).1 + 1) : ℝ) * lt a) (h (eJ l).1) (h ((eJ l).1 + 1)) (n (eJ l).1) (n ((eJ l).1 + 1))) → P t) :
    KerSide R Emb (CK + 2 * E + 2 * Ct + 20 + 2 * max CY 0) P := by sorry
