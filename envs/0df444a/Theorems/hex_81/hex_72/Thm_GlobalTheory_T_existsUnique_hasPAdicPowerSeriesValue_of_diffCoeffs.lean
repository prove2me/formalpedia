-- Prove2me | Theorems.hex_81.hex_72.Thm_GlobalTheory_T_existsUnique_hasPAdicPowerSeriesValue_of_diffCoeffs
-- name    : GlobalTheory.T.existsUnique_hasPAdicPowerSeriesValue_of_diffCoeffs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:42.264494+00:00
-- url     : https://prove2.me/theorems/81727688-4aa3-5a11-9b94-f2a9e99006c2
-- title:
--   T: exists Unique has PAdic Power Series Value of diff Coeffs
-- statement:
--   The T construction uses the exists Unique has PAdic Power Series Value of diff Coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_hasPAdicPowerSeriesValue_of_diffCoeffs : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ f : MvPowerSeries σ Q, DIn (⊤ : Ideal B) f → ∃! q : Q, HasVal p z f q := by sorry
