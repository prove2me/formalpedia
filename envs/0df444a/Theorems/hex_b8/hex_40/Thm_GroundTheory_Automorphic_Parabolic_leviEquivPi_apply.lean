-- Prove2me | Theorems.hex_b8.hex_40.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_apply
-- name    : GroundTheory.Automorphic.Parabolic.leviEquivPi_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:01.238209+00:00
-- url     : https://prove2.me/theorems/b840f38f-f3ab-5883-87bd-a01bcb5d1ea7
-- title:
--   Parabolic: levi Equiv Pi apply
-- statement:
--   The Parabolic construction uses the levi Equiv Pi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L257-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L257-L259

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
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}

theorem GroundTheory.Automorphic.Parabolic.leviEquivPi_apply (m : levi F n β) (a : Set.range β) (k l : Fin (blockSize β a)) :
    ((leviEquivPi F β m a : GL (Fin (blockSize β a)) F) : Matrix _ _ F) k l =
      (m : GL (Fin n) F) (fiberFin β a k).1 (fiberFin β a l).1 := by sorry
