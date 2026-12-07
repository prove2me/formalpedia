-- Prove2me | Theorems.hex_c6.hex_ce.Thm_GlobalTheory_SchwartzHadamard_smooth_bound
-- name    : GlobalTheory.SchwartzHadamard.smooth_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:52.080688+00:00
-- url     : https://prove2.me/theorems/c6ced62a-2c80-587b-ab2c-079f396674a4
-- title:
--   Schwartz Hadamard: smooth bound
-- statement:
--   The Schwartz Hadamard construction uses the smooth bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L46-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L46-L76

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

theorem GlobalTheory.SchwartzHadamard.smooth_bound (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ × Y → E),
    ContDiff ℝ ∞ F → ContDiff ℝ n (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) ∧
      ∀ (x : Y) (w C : ℝ), 0 ≤ w → (∀ s ∈ Set.Icc (0 : ℝ) 1, w * ‖iteratedFDeriv ℝ n (fun x => F (s, x)) x‖ ≤ C) →
        w * ‖iteratedFDeriv ℝ n (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) x‖ ≤ C := by sorry
