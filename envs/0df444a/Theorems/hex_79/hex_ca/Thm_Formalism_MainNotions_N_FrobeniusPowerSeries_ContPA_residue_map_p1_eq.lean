-- Prove2me | Theorems.hex_79.hex_ca.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_residue_map_p1_eq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.residue_map_p1_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:41.059869+00:00
-- url     : https://prove2.me/theorems/79cabafd-2ec7-4dc3-8d82-18002f82153a
-- title:
--   Cont PA: residue map p1 eq
-- statement:
--   The Cont PA construction uses the residue map p1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L142-L150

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.residue_map_p1_eq (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hp : p1 = C (l : O) * e + u * X ^ l) :
    p1.map (IsLocalRing.residue O) = u.map (IsLocalRing.residue O) * X ^ l := by sorry
