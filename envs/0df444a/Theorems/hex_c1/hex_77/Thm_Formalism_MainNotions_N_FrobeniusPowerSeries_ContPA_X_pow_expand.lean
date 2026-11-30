-- Prove2me | Theorems.hex_c1.hex_77.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_X_pow_expand
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.X_pow_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:30.452505+00:00
-- url     : https://prove2.me/theorems/c1778bc8-3ea1-4ddd-86f1-e5e7393afaff
-- title:
--   Cont PA: X pow expand
-- statement:
--   The Cont PA construction uses the X pow expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L161-L171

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.X_pow_expand (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (a : ℕ) :
    (X : O⟦X⟧) ^ (l * a) = ∑ i ∈ Finset.range (a + 1),
      ((↑(hu.unit⁻¹) : O⟦X⟧) ^ a * (-e) ^ (a - i)) * C ((a.choose i : O) * (l : O) ^ (a - i)) * p1 ^ i := by sorry
