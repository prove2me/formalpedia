-- Prove2me | Theorems.hex_bc.hex_65.Thm_GlobalTheory_UnRepCheck_two_primes_of_splitPl
-- name    : GlobalTheory.UnRepCheck.two_primes_of_splitPl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:29.048175+00:00
-- url     : https://prove2.me/theorems/bc6582e8-6872-41de-bfb2-ea477e3a5ac2
-- title:
--   Un Rep Check: two primes of split Pl
-- statement:
--   The Un Rep Check construction uses the two primes of split Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L154-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L154-L165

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

theorem GlobalTheory.UnRepCheck.two_primes_of_splitPl (c : E ≃ₐ[F] E) {v : HeightOneSpectrum (𝓞 F)} (h : SplitPl c v) :
    ∃ P Q : Ideal (𝓞 E), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ P.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
      Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by sorry
