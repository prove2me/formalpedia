-- Prove2me | Theorems.hex_b3.hex_a3.Thm_GlobalTheory_MomCrit_Bp_eq
-- name    : GlobalTheory.MomCrit.Bp_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:39.642058+00:00
-- url     : https://prove2.me/theorems/b3a35d93-9061-468b-8d21-bd34de19e368
-- title:
--   Mom Crit: Bp eq
-- statement:
--   The Mom Crit construction uses the Bp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerCoefficientNormLeOneIffJetsBoundedMeasureM.lean#L84-L89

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

theorem GlobalTheory.MomCrit.Bp_eq {κ : Type} [Fintype κ] (n : κ → ℕ) : Bp n = (∏ i, ((n i).factorial : ℂ)) • Bm n := by sorry
