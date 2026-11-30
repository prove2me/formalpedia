-- Prove2me | Theorems.hex_ad.hex_11.Thm_GlobalTheory_UnRepCheck_det_norm_one
-- name    : GlobalTheory.UnRepCheck.det_norm_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:18.57346+00:00
-- url     : https://prove2.me/theorems/ad11e0f1-8a57-41db-b2da-499a3b9c300b
-- title:
--   Un Rep Check: det norm one
-- statement:
--   The Un Rep Check construction uses the det norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L45-L57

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

theorem GlobalTheory.UnRepCheck.det_norm_one (c : E ≃ₐ[F] E) {n : ℕ} {G : Matrix (Fin n) (Fin n) E} (hG : G.det ≠ 0)
    {g : Matrix (Fin n) (Fin n) (RA F E)} (h : IsUnA c G g) :
    g.det * sg (FiniteAdeleRing (𝓞 F) F) c g.det = 1 := by sorry
