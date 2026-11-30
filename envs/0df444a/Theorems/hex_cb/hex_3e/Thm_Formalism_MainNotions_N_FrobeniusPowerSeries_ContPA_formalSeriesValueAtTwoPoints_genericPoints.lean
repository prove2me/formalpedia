-- Prove2me | Theorems.hex_cb.hex_3e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_formalSeriesValueAtTwoPoints_genericPoints
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.formalSeriesValueAtTwoPoints_genericPoints
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:08:01.092736+00:00
-- url     : https://prove2.me/theorems/cb3ef424-2fae-4d7e-b392-9cafb6a6af61
-- title:
--   Cont PA: formal Series Value At Two Points generic Points
-- statement:
--   The Cont PA construction uses the formal Series Value At Two Points generic Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L217-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L217-L235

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
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.formalSeriesValueAtTwoPoints_genericPoints (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (y be : ℕ) (hbe : 1 ≤ be) :
    cont ϖ ((X : O⟦X⟧) ^ (l * be)) (p1 ^ y) =
      ⨅ i ∈ Finset.range (min y (be - 1) + 1),
        (((IsDiscreteValuationRing.addVal O (l : O)).toNat * (y - i + padicValNat l (y.choose i)) : ℕ) : ℕ∞) := by sorry
