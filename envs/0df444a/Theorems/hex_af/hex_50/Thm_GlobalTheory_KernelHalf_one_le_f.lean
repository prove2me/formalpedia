-- Prove2me | Theorems.hex_af.hex_50.Thm_GlobalTheory_KernelHalf_one_le_f
-- name    : GlobalTheory.KernelHalf.one_le_f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:54:54.634265+00:00
-- url     : https://prove2.me/theorems/af50cdea-9acc-51c4-9d49-8bc199a7cc2d
-- title:
--   Kernel Half: one le f
-- statement:
--   The Kernel Half construction uses the one le f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeWordLocalConstants.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeWordLocalConstants.lean#L136-L141

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_ac.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqTwoMul
import Definitions.hex_bc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormConjVacuumEqRankProductMulStatement
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorUnitExponentialEstimate
import Definitions.hex_9b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTenthStatement
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEleventhStatement
import Definitions.hex_a5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantTwelfthStatement
import Definitions.hex_a7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanLogMetricGeneratorEqMeanPeriodStatement
import Definitions.hex_ee.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyStandardLatticesEqBaseVectorStatement
import Definitions.hex_2b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFiniteStatement
import Definitions.hex_c4.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumDatumNumbersEqHostOfCompatibleStatement
import Definitions.hex_39.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamIpAtNonneg
import Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeWordLocalConstants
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
open GlobalTheory GlobalTheory.KernelHalf
open GlobalTheory.ColNorms GlobalTheory.ColNorms.NumMean

theorem GlobalTheory.KernelHalf.one_le_f (R : Ranks) : (1 : ℝ) ≤ R.f := by sorry
