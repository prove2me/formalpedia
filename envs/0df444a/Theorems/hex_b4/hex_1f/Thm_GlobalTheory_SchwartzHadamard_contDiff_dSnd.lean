-- Prove2me | Theorems.hex_b4.hex_1f.Thm_GlobalTheory_SchwartzHadamard_contDiff_dSnd
-- name    : GlobalTheory.SchwartzHadamard.contDiff_dSnd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:51.248997+00:00
-- url     : https://prove2.me/theorems/b41fba4f-2e36-5115-8b48-dcf7f103ce0a
-- title:
--   Schwartz Hadamard: cont Diff d Snd
-- statement:
--   The Schwartz Hadamard construction uses the cont Diff d Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L21-L23

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArchSch
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
open GlobalTheory GlobalTheory.SchwartzHadamard
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ Y]

theorem GlobalTheory.SchwartzHadamard.contDiff_dSnd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Y → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (dSnd F) := by sorry
