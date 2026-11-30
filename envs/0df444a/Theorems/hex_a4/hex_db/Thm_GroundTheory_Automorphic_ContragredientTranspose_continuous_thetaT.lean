-- Prove2me | Theorems.hex_a4.hex_db.Thm_GroundTheory_Automorphic_ContragredientTranspose_continuous_thetaT
-- name    : GroundTheory.Automorphic.ContragredientTranspose.continuous_thetaT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:36:12.692296+00:00
-- url     : https://prove2.me/theorems/a4db3a56-18c4-43f4-b0b9-ba76f15f4e9f
-- title:
--   Contragredient Transpose: continuous theta T
-- statement:
--   The Contragredient Transpose construction uses the continuous theta T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/GelfandKazhdan.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/GelfandKazhdan.lean#L109-L110

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] {n : ℕ}
variable [TopologicalSpace F]

theorem GroundTheory.Automorphic.ContragredientTranspose.continuous_thetaT [IsTopologicalRing F] : Continuous (thetaT : GL (Fin n) F → GL (Fin n) F) := by sorry
