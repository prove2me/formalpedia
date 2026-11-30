-- Prove2me | Theorems.hex_b7.hex_ab.Thm_GlobalTheory_UnRepCheck_splitPl_of_two_primes
-- name    : GlobalTheory.UnRepCheck.splitPl_of_two_primes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:43:20.144891+00:00
-- url     : https://prove2.me/theorems/b7abcdba-a3dc-43cf-bc9c-3182de2a9042
-- title:
--   Un Rep Check: split Pl of two primes
-- statement:
--   The Un Rep Check construction uses the split Pl of two primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L167-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AdelicSplittingExamples/TwoPrimesOfSplitPl.lean#L167-L195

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

theorem GlobalTheory.UnRepCheck.splitPl_of_two_primes [NumberField E] (c : E ≃ₐ[F] E) (hc : c ≠ 1) (h2 : Module.finrank F E = 2)
    {v : HeightOneSpectrum (𝓞 F)} {P Q : Ideal (𝓞 E)} (hP : P.IsPrime) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (h1 : P.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (h1' : Q.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) :
    SplitPl c v := by sorry
