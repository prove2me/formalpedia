-- Prove2me | Theorems.hex_b7.hex_49.Thm_GlobalTheory_UnRepCheck_congAtA_mul
-- name    : GlobalTheory.UnRepCheck.congAtA_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:05.510986+00:00
-- url     : https://prove2.me/theorems/b749893a-f300-5a57-af74-ff05d5d9698f
-- title:
--   Un Rep Check: cong At A mul
-- statement:
--   The Un Rep Check construction uses the cong At A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L88-L100

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_TwoPrimesOfSplitPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnRepCheck
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] [NumberField F]

theorem GlobalTheory.UnRepCheck.congAtA_mul {n N D : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {k k' : Matrix (Fin n) (Fin n) (RA F E)}
    (h : CongAtA F L N D k) (h' : CongAtA F L N D k') : CongAtA F L N D (k * k') := by sorry
