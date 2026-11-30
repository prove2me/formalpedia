-- Prove2me | Theorems.hex_ca.hex_75.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Xplus__59c8424aef6d
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Xplus__59c8424aef6d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:56.929684+00:00
-- url     : https://prove2.me/theorems/ca754d0f-de4a-5118-b5ae-1bc7a6c31a58
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem Xplus  59c8424aef6d: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem Xplus  59c8424aef6d
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem Xplus  59c8424aef6d construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem Xplus  59c8424aef6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L102-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L102-L119

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {y y' : LFlag S r T'}
  {n m : S.V ≃ₗ[E] S.V}

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Xplus__59c8424aef6d (h : DC Λ F y y' n m) {v : S.V} : v ∈ Xplus y' ↔ n.symm v ∈ Xplus y := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«mem_Xplus'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Xplus__59c8424aef6d
