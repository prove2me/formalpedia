-- Prove2me | Theorems.hex_6b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:57.690129+00:00
-- url     : https://prove2.me/theorems/6b6e6901-4542-5663-960e-ca3b8d0d4ea5
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration rank saturation eac016b7948a: P2 M Ground Theory Heights  Heights Canonical Filtration rank saturation eac016b7948a
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration rank saturation eac016b7948a construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration rank saturation eac016b7948a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L71-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L71-L86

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a (G : Submodule (𝓞 K) E.carrier) : E.rank (saturation E G) = E.rank G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«rank_saturation» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a
