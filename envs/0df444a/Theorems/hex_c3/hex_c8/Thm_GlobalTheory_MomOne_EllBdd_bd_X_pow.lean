-- Prove2me | Theorems.hex_c3.hex_c8.Thm_GlobalTheory_MomOne_EllBdd_bd_X_pow
-- name    : GlobalTheory.MomOne.EllBdd.bd_X_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:59:09.073615+00:00
-- url     : https://prove2.me/theorems/c3c87bbf-f159-5d00-b03b-1eeb1e8b9acd
-- title:
--   Ell Bdd: bd X pow
-- statement:
--   The Ell Bdd construction uses the bd X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesCoeffBoundedTaylorEllipticOfPoles.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CpSeriesCoeffBoundedTaylorEllipticOfPoles.lean#L23-L26

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_b8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEllipticFunctionMulProdEqXy
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffBoundedTaylorEllipticOfPoles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.EllBdd
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.EllBdd.bd_X_pow (k : ℕ) : Bd 1 (X ^ k : ℂ_[q]⟦X⟧) := by sorry
