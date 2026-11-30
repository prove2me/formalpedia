-- Prove2me | Theorems.hex_5d.hex_ee.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_pow_mem_span_of_sub
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.pow_mem_span_of_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:59:31.076672+00:00
-- url     : https://prove2.me/theorems/5dee674b-589a-5e74-9f6c-419d01c61d98
-- title:
--   Cont PA: pow mem span of sub
-- statement:
--   The Cont PA construction uses the pow mem span of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L25-L42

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.pow_mem_span_of_sub {R : Type*} [CommRing R] {x x' t : R}
    (h : x - x' ∈ Ideal.span {t}) (n a : ℕ) :
    x ^ n ∈ Ideal.span {t ^ (n + 1 - a), x' ^ a} := by sorry
