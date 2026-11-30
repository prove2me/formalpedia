-- Prove2me | Theorems.hex_8a.hex_98.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam__16459e42e50c
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam__16459e42e50c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:04.22599+00:00
-- url     : https://prove2.me/theorems/8a9854ed-9f8b-5197-a034-59416b73f03b
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem XLam  16459e42e50c: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem XLam  16459e42e50c
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem XLam  16459e42e50c construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem XLam  16459e42e50c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L51-L53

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

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam__16459e42e50c (h : DC Λ F y y' n m) {v : S.V} : v ∈ XLam Λ y' ↔ n.symm v ∈ XLam Λ y := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«mem_XLam'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam__16459e42e50c
