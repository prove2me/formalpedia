-- Prove2me | Theorems.hex_a3.hex_96.Thm_GroundTheory_Automorphic_Parabolic_coe_leviBlock
-- name    : GroundTheory.Automorphic.Parabolic.coe_leviBlock
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:20.563079+00:00
-- url     : https://prove2.me/theorems/a39689a0-535f-4e16-87a3-91be830fd1d1
-- title:
--   Parabolic: coe levi Block
-- statement:
--   The Parabolic construction uses the coe levi Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L121-L123

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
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
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.Parabolic.coe_leviBlock (m : levi F n β) (a : Set.range β) :
    ((leviBlock F m a : GL (Fiber β a) F) : Matrix (Fiber β a) (Fiber β a) F) =
      blocks β F ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a := by sorry
