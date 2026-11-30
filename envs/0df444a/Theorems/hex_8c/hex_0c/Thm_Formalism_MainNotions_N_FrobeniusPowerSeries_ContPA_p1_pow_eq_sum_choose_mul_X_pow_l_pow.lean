-- Prove2me | Theorems.hex_8c.hex_0c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_eq_sum_choose_mul_X_pow_l_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_eq_sum_choose_mul_X_pow_l_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:51:44.302467+00:00
-- url     : https://prove2.me/theorems/8c0cd1e1-e765-50d1-90e6-5f41798ce06e
-- title:
--   Cont PA: p1 pow eq sum choose mul X pow l pow
-- statement:
--   The Cont PA construction uses the p1 pow eq sum choose mul X pow l pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L173-L179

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
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_eq_sum_choose_mul_X_pow_l_pow (hp : p1 = C (l : O) * e + u * X ^ l) (y : ℕ) :
    p1 ^ y = ∑ i ∈ Finset.range (y + 1),
      (u ^ i * e ^ (y - i)) * C ((y.choose i : O) * (l : O) ^ (y - i)) * ((X : O⟦X⟧) ^ l) ^ i := by sorry
