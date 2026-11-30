-- Prove2me | Theorems.hex_94.hex_2f.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_center
-- name    : GroundTheory.Automorphic.Parabolic.blockEmb_mem_center
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:15:08.984905+00:00
-- url     : https://prove2.me/theorems/942fa31a-bd32-56f4-81a9-98b68231fbf7
-- title:
--   Parabolic: block Emb mem center
-- statement:
--   The Parabolic construction uses the block Emb mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L102-L114

import Mathlib
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_2f.hex_e1.Def_GroundTheory_AutomorphicForms_CuspidalSplitting
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {δ : Fin n → ℕ}

theorem GroundTheory.Automorphic.Parabolic.blockEmb_mem_center {a : Set.range δ} {z : GL (Fin (blockSize δ a)) F}
    (hz : z ∈ Subgroup.center (GL (Fin (blockSize δ a)) F)) :
    blockEmb F δ a z ∈ Subgroup.center (levi F n δ) := by sorry
