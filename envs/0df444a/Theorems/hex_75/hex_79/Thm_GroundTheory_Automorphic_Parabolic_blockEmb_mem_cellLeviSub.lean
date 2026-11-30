-- Prove2me | Theorems.hex_75.hex_79.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_cellLeviSub
-- name    : GroundTheory.Automorphic.Parabolic.blockEmb_mem_cellLeviSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:09.529151+00:00
-- url     : https://prove2.me/theorems/757976a2-196e-5c54-a70a-5cd2fd8e700f
-- title:
--   Parabolic: block Emb mem cell Levi Sub
-- statement:
--   The Parabolic construction uses the block Emb mem cell Levi Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLevi.lean#L124-L128

import Mathlib
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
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
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.blockEmb_mem_cellLeviSub {a : Set.range δ} {y : GL (Fin (blockSize δ a)) F}
    (hy : y ∈ unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a)) :
    blockEmb F δ a y ∈ cellLeviSub F β δ w := by sorry
