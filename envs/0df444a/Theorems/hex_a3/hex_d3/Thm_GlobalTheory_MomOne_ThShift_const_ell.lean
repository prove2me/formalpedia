-- Prove2me | Theorems.hex_a3.hex_d3.Thm_GlobalTheory_MomOne_ThShift_const_ell
-- name    : GlobalTheory.MomOne.ThShift.const_ell
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:00:57.793052+00:00
-- url     : https://prove2.me/theorems/a3d3c49d-b956-51af-b55a-e784f48f189a
-- title:
--   Th Shift: const ell
-- statement:
--   The Th Shift construction uses the const ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeWeylOperatorEqThetaRootOfUnityShift.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeWeylOperatorEqThetaRootOfUnityShift.lean#L35-L38

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_38.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesMultiplicativeChart
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_0f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowersStatement
import Definitions.hex_c2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaNormQuotientEllipticUnitSeriesStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Definitions.hex_35.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesShiftEqTranslateStatement
import Definitions.hex_7f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeWeylOperatorEqThetaRootOfUnityShift
import Theorems.hex_50.hex_92.Thm_GlobalTheory_MomOne_AtAdd_const_ell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThShift
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ThShift.const_ell (ω : ℂ_[q]) : constantCoeff (C ω * logS : ℂ_[q]⟦X⟧) = 0 := by sorry
