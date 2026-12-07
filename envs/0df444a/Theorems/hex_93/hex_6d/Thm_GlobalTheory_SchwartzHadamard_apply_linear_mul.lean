-- Prove2me | Theorems.hex_93.hex_6d.Thm_GlobalTheory_SchwartzHadamard_apply_linear_mul
-- name    : GlobalTheory.SchwartzHadamard.apply_linear_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:12.798294+00:00
-- url     : https://prove2.me/theorems/936d3b77-dff8-5a8a-b27e-03d5c91c37ad
-- title:
--   Schwartz Hadamard: apply linear mul
-- statement:
--   The Schwartz Hadamard construction uses the apply linear mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L239-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L239-L278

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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
open Complex GlobalTheory.CharFormDeriv

theorem GlobalTheory.SchwartzHadamard.apply_linear_mul (T : 𝓢(Y, ℂ) →L[ℂ] ℂ) (L : Y →L[ℝ] ℝ)
    (hT : ∀ t : ℝ, ∀ f f' : 𝓢(Y, ℂ), (∀ x, f' x = Complex.exp ((I * t) * (L x : ℂ)) * f x) → T f' = T f)
    (f g : 𝓢(Y, ℂ)) (hg : ∀ x, g x = (L x : ℂ) * f x) : T g = 0 := by sorry
