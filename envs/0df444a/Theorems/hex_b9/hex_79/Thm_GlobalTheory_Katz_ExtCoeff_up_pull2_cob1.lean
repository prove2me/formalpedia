-- Prove2me | Theorems.hex_b9.hex_79.Thm_GlobalTheory_Katz_ExtCoeff_up_pull2_cob1
-- name    : GlobalTheory.Katz.ExtCoeff.up_pull2_cob1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:12.670761+00:00
-- url     : https://prove2.me/theorems/b9791ad0-a838-5bcc-8697-7f83b5d99772
-- title:
--   Ext Coeff: up pull2 cob1
-- statement:
--   The Ext Coeff construction uses the up pull2 cob1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpPull2Cob1.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UpPull2Cob1.lean#L62-L65

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.ExtCoeff
variable {O E : Type} [CommRing O] [CommRing E] {d : ℕ}

theorem GlobalTheory.Katz.ExtCoeff.up_pull2_cob1 : ∀ (O E : Type) [CommRing O] [CommRing E] [Algebra O E] (d : ℕ), (∀ (φ : Fin d → MvPowerSeries (Fin d) O) (t : MvPowerSeries (Fin d ⊕ Fin d) O), (∀ i, constantCoeff (φ i) = 0) → pull2 (up E φ) (map (algebraMap O E) t) = map (algebraMap O E) (pull2 φ t)) ∧ ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O) (s : MvPowerSeries (Fin d) O), (∀ i, constantCoeff (μ i) = 0) → cob1 (up E μ) (map (algebraMap O E) s) = map (algebraMap O E) (cob1 μ s) := by sorry
