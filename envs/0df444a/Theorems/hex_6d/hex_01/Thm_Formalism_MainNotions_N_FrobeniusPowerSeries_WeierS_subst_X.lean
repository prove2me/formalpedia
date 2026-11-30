-- Prove2me | Theorems.hex_6d.hex_01.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_WeierS_subst_X
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS.subst_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:51:21.432251+00:00
-- url     : https://prove2.me/theorems/6d01e896-eb12-40ed-8b73-9a8b93fa266c
-- title:
--   Weier S: subst X
-- statement:
--   The Weier S construction uses the subst X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/EqZeroOfForallMemCoeffFiltration.lean#L198-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/EqZeroOfForallMemCoeffFiltration.lean#L198-L202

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.WeierS.subst_X (hg : constantCoeff g ∈ IsLocalRing.maximalIdeal O) : subst hg (X : O⟦X⟧) = g := by sorry
