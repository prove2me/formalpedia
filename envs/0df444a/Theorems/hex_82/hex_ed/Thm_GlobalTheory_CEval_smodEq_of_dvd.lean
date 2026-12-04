-- Prove2me | Theorems.hex_82.hex_ed.Thm_GlobalTheory_CEval_smodEq_of_dvd
-- name    : GlobalTheory.CEval.smodEq_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:27.781376+00:00
-- url     : https://prove2.me/theorems/82ed0be3-2a06-5b9e-bcef-182a655baa20
-- title:
--   CEval: smod Eq of dvd
-- statement:
--   The CEval construction uses the smod Eq of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicContinuousEvaluationExistsUniqueSubstNatura.lean#L15-L18

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CEval
variable {A : Type} [CommRing A] (p : ℕ)

theorem GlobalTheory.CEval.smodEq_of_dvd (m : ℕ) {y z : A} (h : (p : A) ^ m ∣ y - z) :
    y ≡ z [SMOD ((Ideal.span {(p : A)}) ^ m • ⊤ : Submodule A A)] := by sorry
