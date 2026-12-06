-- Prove2me | Theorems.hex_81.hex_83.Thm_GlobalTheory_CharLog_exists_log_char_period
-- name    : GlobalTheory.CharLog.exists_log_char_period
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:55:40.875277+00:00
-- url     : https://prove2.me/theorems/8183f651-cd01-5679-b751-4a139ae7b157
-- title:
--   Char Log: exists log char period
-- statement:
--   The Char Log construction uses the exists log char period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiLogarithmOfDualCharacter.lean#L38-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuasiLogarithmOfDualCharacter.lean#L38-L71

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharSeriesStatement
import Definitions.hex_97.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacterStatement
import Definitions.hex_5f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesLinearCoefficientsMvPowerSeriesFormalStatement
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1FormalLogMapMemKerStatement
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFormalLogSubSmulIntegralStatement
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogEqSumLinearCoefficientsFormExplicitStatement
import Definitions.hex_c3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFormalLogLiftCharacterSeriesStatement
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiLogarithmOfDualCharacter
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc

theorem GlobalTheory.CharLog.exists_log_char_period : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ χ : G.dual.Tate, ∃ (f : MvPowerSeries (Fin d) F.Q) (w : Fin d → F.B), QL μ' ⊤ f ∧ In (RingHom.ker F.θ) (cob1 (up F.Q μ') f) ∧ In (⊤ : Ideal F.B) (frob p F.s f - (p : F.Q) • f) ∧ (∀ i, lin f i = algebraMap F.B F.Q (w i)) ∧ dlog G χ = ∑ i, F.θ (w i) • c.form i ∧ ∀ t, c.HasPeriod F.θ t f (F.a (Sandwich.mu ε * ofPadic p O (epsPairing hε G t χ))) := by sorry
