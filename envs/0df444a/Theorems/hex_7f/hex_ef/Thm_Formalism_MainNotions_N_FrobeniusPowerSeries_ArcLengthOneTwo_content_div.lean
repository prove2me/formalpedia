-- Prove2me | Theorems.hex_7f.hex_ef.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_content_div
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.content_div
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:12.434668+00:00
-- url     : https://prove2.me/theorems/7fefff85-fb9e-55ec-a036-f9b705599e80
-- title:
--   Arc Length One Two: content div
-- statement:
--   The Arc Length One Two construction uses the content div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L29-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L29-L91

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.content_div {l : ℕ} [hlp : Fact l.Prime] (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hl0 : (l : O) ≠ 0) {P Q w ε U₀ U₁ : O⟦X⟧} (hε : IsUnit ε)
    (hP : P = C (l : O) * ε + w * Q ^ l) (hPd : IsDist P) (hPw : 1 ≤ wdeg P) (b₀ y κ : ℕ) (hy : 1 ≤ y)
    (x : O) (heq : C (l : O) ^ κ * U₀ - Q ^ b₀ * C x = P ^ y * U₁) :
    ∃ x' : O, x = (l : O) ^ (κ - deA l b₀ y) * x' := by sorry
