-- Prove2me | Theorems.hex_94.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mul_blockRest
-- name    : GroundTheory.Automorphic.Parabolic.blockEmb_mul_blockRest
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:15:00.2522+00:00
-- url     : https://prove2.me/theorems/94c574f1-5328-5cba-82ef-460a5a0a4861
-- title:
--   Parabolic: block Emb mul block Rest
-- statement:
--   The Parabolic construction uses the block Emb mul block Rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthLeviBlock.lean#L92-L100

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

theorem GroundTheory.Automorphic.Parabolic.blockEmb_mul_blockRest (a : Set.range δ) (x : levi F n δ) :
    blockEmb F δ a (leviEquivPi F δ x a) * blockRest F δ a x = x := by sorry
