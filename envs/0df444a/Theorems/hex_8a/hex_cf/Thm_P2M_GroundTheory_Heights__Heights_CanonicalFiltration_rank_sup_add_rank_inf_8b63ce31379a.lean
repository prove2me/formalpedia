-- Prove2me | Theorems.hex_8a.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:02.617136+00:00
-- url     : https://prove2.me/theorems/8acfe64b-3d0f-5c4c-abf4-d25f5348b973
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration rank sup add rank inf 8b63ce31379a: P2 M Ground Theory Heights  Heights Canonical Filtration rank sup add rank inf 8b63ce31379a
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration rank sup add rank inf 8b63ce31379a construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration rank sup add rank inf 8b63ce31379a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L19-L25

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a (A B : Submodule (𝓞 K) E.carrier) :
    E.rank (A ⊔ B) + E.rank (A ⊓ B) = E.rank A + E.rank B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«rank_sup_add_rank_inf» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a
