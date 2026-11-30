-- Prove2me | Theorems.hex_48.hex_ca.Thm_GlobalTheory_UnRepCheck_hermA_smul_left
-- name    : GlobalTheory.UnRepCheck.hermA_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:54:07.442642+00:00
-- url     : https://prove2.me/theorems/48cadebe-1a13-4cd6-992c-610ef9991edd
-- title:
--   Un Rep Check: herm A smul left
-- statement:
--   The Un Rep Check construction uses the herm A smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L17-L19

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

theorem GlobalTheory.UnRepCheck.hermA_smul_left (c : E ≃ₐ[F] E) {n : ℕ} (G : Matrix (Fin n) (Fin n) E) (a : RA F E)
    (x y : Fin n → RA F E) : hermA c G (a • x) y = a * hermA c G x y := by sorry
