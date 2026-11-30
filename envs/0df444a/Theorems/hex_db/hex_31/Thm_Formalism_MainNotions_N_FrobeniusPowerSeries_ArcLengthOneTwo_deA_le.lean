-- Prove2me | Theorems.hex_db.hex_31.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_deA_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.deA_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:06.640608+00:00
-- url     : https://prove2.me/theorems/db31bde0-09dd-5d96-b6d0-a18fa7f7dec4
-- title:
--   Arc Length One Two: de A le
-- statement:
--   The Arc Length One Two construction uses the de A le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L94-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentStep.lean#L94-L123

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
omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.deA_le {l : ℕ} [hlp : Fact l.Prime] (b₀ y : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b₀) :
    (deA l b₀ y : ℝ) ≤ max 0 ((b₀ : ℝ) / l - y + 2 + Real.logb l b₀) + 1 := by sorry
