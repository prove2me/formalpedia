-- Prove2me | Theorems.hex_cf.hex_b7.Thm_GlobalTheory_UnRepCheck_congAtA_mod_zero
-- name    : GlobalTheory.UnRepCheck.congAtA_mod_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:18.564213+00:00
-- url     : https://prove2.me/theorems/cfb75f97-92fd-4850-a940-99a4d729c778
-- title:
--   Un Rep Check: cong At A mod zero
-- statement:
--   The Un Rep Check construction uses the cong At A mod zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L65-L75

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

theorem GlobalTheory.UnRepCheck.congAtA_mod_zero {n N : ℕ} (hN : N ≠ 1) (L : Submodule (𝓞 E) (Fin n → E))
    {k : Matrix (Fin n) (Fin n) (RA F E)} (h : CongAtA F L N 0 k) :
    ∀ z ∈ hat F (L : Set (Fin n → E)), k *ᵥ z = z := by sorry
