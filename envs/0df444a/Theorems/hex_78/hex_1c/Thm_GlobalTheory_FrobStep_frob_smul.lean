-- Prove2me | Theorems.hex_78.hex_1c.Thm_GlobalTheory_FrobStep_frob_smul
-- name    : GlobalTheory.FrobStep.frob_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:55:54.153432+00:00
-- url     : https://prove2.me/theorems/781c9cd1-57d6-535a-b61f-6881628cf23f
-- title:
--   Frob Step: frob smul
-- statement:
--   The Frob Step construction uses the frob smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesFrobeniusTwistLinearCombinationModInt.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesFrobeniusTwistLinearCombinationModInt.lean#L19-L24

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesFrobeniusTwistLinearCombinationModInt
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
open GlobalTheory GlobalTheory.FrobStep
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.FrobStep.frob_smul (p : ℕ) (hp : p ≠ 0) {σ : Type} (τ : B →+* B) (s : Q →+* Q)
    (hs : ∀ b, s (algebraMap B Q b) = algebraMap B Q (τ b)) (b : B) (f : MvPowerSeries σ Q) :
    frob p s (algebraMap B Q b • f) = algebraMap B Q (τ b) • frob p s f := by sorry
