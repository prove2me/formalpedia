-- Prove2me | Theorems.hex_7e.hex_13.Thm_GlobalTheory_MomCrit_eval_descPochhammer
-- name    : GlobalTheory.MomCrit.eval_descPochhammer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:31.418025+00:00
-- url     : https://prove2.me/theorems/7e131de3-6e97-54b5-809d-da86bf0b6381
-- title:
--   Mom Crit: eval desc Pochhammer
-- statement:
--   The Mom Crit construction uses the eval desc Pochhammer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L91-L114

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomCrit.eval_descPochhammer (ι : ℂ ≃+* ℂ_[q]) {κ : Type} (a : κ → ℤ_[q]) (i : κ) (k : ℕ) :
    MvPolynomial.eval₂Hom (ι : ℂ →+* ℂ_[q]) (fun i => zc (a i))
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ k)) =
      (k.factorial : ℂ_[q]) * zc (Ring.choose (a i) k) := by sorry
