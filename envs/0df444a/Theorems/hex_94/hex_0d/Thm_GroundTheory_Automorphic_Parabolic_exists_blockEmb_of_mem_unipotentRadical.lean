-- Prove2me | Theorems.hex_94.hex_0d.Thm_GroundTheory_Automorphic_Parabolic_exists_blockEmb_of_mem_unipotentRadical
-- name    : GroundTheory.Automorphic.Parabolic.exists_blockEmb_of_mem_unipotentRadical
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:15:10.093744+00:00
-- url     : https://prove2.me/theorems/940dbe3b-faf8-5d72-9e27-e4d87c7a0d89
-- title:
--   Parabolic: exists block Emb of mem unipotent Radical
-- statement:
--   The Parabolic construction uses the exists block Emb of mem unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L207-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L207-L223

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

theorem GroundTheory.Automorphic.Parabolic.exists_blockEmb_of_mem_unipotentRadical {a : Set.range δ} {ε : Fin (blockSize δ a) → ℕ}
    (u : levi F n δ) (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n (blockExtend δ a ε)) :
    ∃ y ∈ unipotentRadical F (blockSize δ a) ε, blockEmb F δ a y = u := by sorry
