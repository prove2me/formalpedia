-- Prove2me | Theorems.hex_c7.hex_76.Thm_GlobalTheory_MomCrit_momInt_iff_norm_mahler_le
-- name    : GlobalTheory.MomCrit.momInt_iff_norm_mahler_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:36.717524+00:00
-- url     : https://prove2.me/theorems/c77611fa-9917-43e0-aa78-40f25a4f4912
-- title:
--   Mom Crit: mom Int iff norm mahler le
-- statement:
--   The Mom Crit construction uses the mom Int iff norm mahler le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L217-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L217-L265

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

theorem GlobalTheory.MomCrit.momInt_iff_norm_mahler_le : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℂ V] (κ : Type) [Fintype κ] (v : κ → V) (G : V → ℂ), ContDiff ℂ ⊤ G →
      (MomInt ι v G ↔ ∀ n, ‖ι (mahler v G n)‖ ≤ 1) := by sorry
