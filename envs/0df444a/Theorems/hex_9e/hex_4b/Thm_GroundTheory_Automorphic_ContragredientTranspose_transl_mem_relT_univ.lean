-- Prove2me | Theorems.hex_9e.hex_4b.Thm_GroundTheory_Automorphic_ContragredientTranspose_transl_mem_relT_univ
-- name    : GroundTheory.Automorphic.ContragredientTranspose.transl_mem_relT_univ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T02:56:27.303348+00:00
-- url     : https://prove2.me/theorems/9e4b79ce-f982-5d79-99ea-7b538379e5ec
-- title:
--   Contragredient Transpose: transl mem rel T univ
-- statement:
--   The Contragredient Transpose construction uses the transl mem rel T univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/GelfandKazhdan.lean#L395-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ContragredientTranspose/GelfandKazhdan.lean#L395-L436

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
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}

theorem GroundTheory.Automorphic.ContragredientTranspose.transl_mem_relT_univ (h : ConjAct (GL (Fin n) F)) {f : GL (Fin n) F → ℂ}
    (hf : f ∈ relT (univ : Set (GL (Fin n) F))) : transl h f ∈ relT (univ : Set (GL (Fin n) F)) := by sorry
