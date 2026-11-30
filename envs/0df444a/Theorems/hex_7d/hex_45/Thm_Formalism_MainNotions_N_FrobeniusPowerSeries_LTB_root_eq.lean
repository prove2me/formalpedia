-- Prove2me | Theorems.hex_7d.hex_45.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_root_eq
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.root_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:35.034883+00:00
-- url     : https://prove2.me/theorems/7d45dc1b-6732-4041-9596-aa5504252f0c
-- title:
--   LTB: root eq
-- statement:
--   The LTB construction uses the root eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ThetaAtRootAlt.lean#L14-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ThetaAtRootAlt.lean#L14-L68

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.root_eq (l : ℕ) [hp : Fact l.Prime] {x₀ y w : O} (hx : x₀ ≠ 0)
    (hrx : (1 + x₀) ^ l = 1) (hry : (1 + y) ^ l = 1)
    (hw : w ∈ IsLocalRing.maximalIdeal O) (hyw : y - x₀ = x₀ * w) : y = x₀ := by sorry
