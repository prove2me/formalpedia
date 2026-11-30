-- Prove2me | Theorems.hex_9f.hex_05.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL__4856f3b21a1f
-- name    : P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL__4856f3b21a1f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:55.975548+00:00
-- url     : https://prove2.me/theorems/9f058ee2-1be6-5613-90c4-4c55e3d2f2ab
-- title:
--   P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem YL  4856f3b21a1f: P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem YL  4856f3b21a1f
-- statement:
--   The P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem YL  4856f3b21a1f construction uses the P2 M PI Unitary Group Mass Formula Scal Rel Rep Free mem YL  4856f3b21a1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L125-L127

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

theorem P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL__4856f3b21a1f (h : DC Λ F y y' n m) (w : S.V) : w ∈ Ylift' Λ F y' ↔ n.symm w ∈ Ylift' Λ F y := by sorry

alias «PI».«UnitaryGroupMassFormula».«ScalRelRepFree».«mem_YL'» := P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_YL__4856f3b21a1f
