-- Prove2me | Theorems.hex_7e.hex_d8.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_natCast_ne_zero__a31d7d0bdeb1
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_natCast_ne_zero__a31d7d0bdeb1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:24:00.803874+00:00
-- url     : https://prove2.me/theorems/7ed8161b-a7b6-4bd0-adc2-6f0f35e828a2
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Cont PA nat Cast ne zero  a31d7d0bdeb1: P2 M Formalism Main Notions N Frobenius Power Series Cont PA nat Cast ne zero  a31d7d0bdeb1
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Cont PA nat Cast ne zero  a31d7d0bdeb1 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Cont PA nat Cast ne zero  a31d7d0bdeb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L74-L78

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_natCast_ne_zero__a31d7d0bdeb1 {l : ℕ} [Fact l.Prime] (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hl0 : (l : O) ≠ 0) {n : ℕ} (hn : n ≠ 0) : (n : O) ≠ 0 := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ContPA».«natCast_ne_zero'» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_natCast_ne_zero__a31d7d0bdeb1
