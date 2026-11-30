-- Prove2me | Theorems.hex_a5.hex_fe.Thm_GroundTheory_Automorphic_Parabolic_fiberFin_symm_apply_blockOf
-- name    : GroundTheory.Automorphic.Parabolic.fiberFin_symm_apply_blockOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:15.183224+00:00
-- url     : https://prove2.me/theorems/a5fec768-a2f4-532b-9e03-3f3ecd54aec9
-- title:
--   Parabolic: fiber Fin symm apply block Of
-- statement:
--   The Parabolic construction uses the fiber Fin symm apply block Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L261-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesProduct.lean#L261-L263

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

theorem GroundTheory.Automorphic.Parabolic.fiberFin_symm_apply_blockOf (i : Fin n) :
    (fiberFin β (blockOf β i) ((fiberFin β (blockOf β i)).symm ⟨i, rfl⟩)).1 = i := by sorry
