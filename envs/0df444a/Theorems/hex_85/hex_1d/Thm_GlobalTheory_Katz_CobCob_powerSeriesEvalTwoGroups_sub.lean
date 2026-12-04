-- Prove2me | Theorems.hex_85.hex_1d.Thm_GlobalTheory_Katz_CobCob_powerSeriesEvalTwoGroups_sub
-- name    : GlobalTheory.Katz.CobCob.powerSeriesEvalTwoGroups_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:40:26.460233+00:00
-- url     : https://prove2.me/theorems/851d2a6b-63e7-58fe-ad82-88033a242132
-- title:
--   Cob Cob: power Series Eval Two Groups sub
-- statement:
--   The Cob Cob construction uses the power Series Eval Two Groups sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundaryTwoCoboundaryOne.lean#L60-L62

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}

theorem GlobalTheory.Katz.CobCob.powerSeriesEvalTwoGroups_sub {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (c c' : MvPowerSeries (Fin d ⊕ Fin d) R) :
    at2 (c - c') u v = at2 c u v - at2 c' u v := by sorry
