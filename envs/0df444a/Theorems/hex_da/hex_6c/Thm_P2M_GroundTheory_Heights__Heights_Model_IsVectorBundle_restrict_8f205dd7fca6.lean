-- Prove2me | Theorems.hex_da.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6
-- name    : P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:30.383143+00:00
-- url     : https://prove2.me/theorems/da6ce3a9-acc4-5f98-9421-fbb0d07caf5c
-- title:
--   P2 M Ground Theory Heights  Heights Model Is Vector Bundle restrict 8f205dd7fca6: P2 M Ground Theory Heights  Heights Model Is Vector Bundle restrict 8f205dd7fca6
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Is Vector Bundle restrict 8f205dd7fca6 construction uses the P2 M Ground Theory Heights  Heights Model Is Vector Bundle restrict 8f205dd7fca6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadBundle.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadBundle.lean#L15-L42

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_90.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInside
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6 {U Y : Scheme.{u}} (g : U ⟶ Y) [IsOpenImmersion g] {M : Y.Modules}
    (hM : IsVectorBundle M) : IsVectorBundle (M.restrict g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«IsVectorBundle».«restrict» := P2M_GroundTheory_Heights__Heights_Model_IsVectorBundle_restrict_8f205dd7fca6
