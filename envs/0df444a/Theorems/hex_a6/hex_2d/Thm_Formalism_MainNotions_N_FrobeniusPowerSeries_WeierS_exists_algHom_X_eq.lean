-- Prove2me | Theorems.hex_a6.hex_2d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_exists_algHom_X_eq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS.exists_algHom_X_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:12.393011+00:00
-- url     : https://prove2.me/theorems/a62d94c7-6278-5c00-a351-248281ae6070
-- title:
--   Weier S: exists alg Hom X eq
-- statement:
--   The Weier S construction uses the exists alg Hom X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/EqZeroOfForallMemCoeffFiltration.lean#L211-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/EqZeroOfForallMemCoeffFiltration.lean#L211-L212

import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Definitions.hex_77.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_EqZeroOfForallMemCoeffFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {g : O⟦X⟧}

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS.exists_algHom_X_eq (hg : constantCoeff g ∈ IsLocalRing.maximalIdeal O) :
    ∃ h : O⟦X⟧ →ₐ[O] O⟦X⟧, h X = g := by sorry
