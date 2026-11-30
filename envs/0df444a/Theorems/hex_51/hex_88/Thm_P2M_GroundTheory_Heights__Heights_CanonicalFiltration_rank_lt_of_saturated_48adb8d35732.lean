-- Prove2me | Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:30.24144+00:00
-- url     : https://prove2.me/theorems/5188bbad-b30b-5dc8-a659-c1ad12a2fba5
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration rank lt of saturated 48adb8d35732: P2 M Ground Theory Heights  Heights Canonical Filtration rank lt of saturated 48adb8d35732
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration rank lt of saturated 48adb8d35732 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration rank lt of saturated 48adb8d35732 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L43-L46

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732 {F H : Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFH : F < H) :
    E.rank F < E.rank H := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«rank_lt_of_saturated» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
