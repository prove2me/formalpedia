-- Prove2me | Theorems.hex_d6.hex_17.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_saturated_of_saturation_le_0828bf06382b
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_saturated_of_saturation_le_0828bf06382b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:02.427141+00:00
-- url     : https://prove2.me/theorems/d61728e7-3976-547a-871f-2e12e51b0eb2
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration saturated of saturation le 0828bf06382b: P2 M Ground Theory Heights  Heights Canonical Filtration saturated of saturation le 0828bf06382b
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration saturated of saturation le 0828bf06382b construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration saturated of saturation le 0828bf06382b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L67-L69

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_saturated_of_saturation_le_0828bf06382b {G : Submodule (𝓞 K) E.carrier} (h : saturation E G ≤ G) :
    E.Saturated G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«saturated_of_saturation_le» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_saturated_of_saturation_le_0828bf06382b
