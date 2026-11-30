-- Prove2me | Theorems.hex_9e.hex_9c.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_sg_move
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.sg_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:49:40.080523+00:00
-- url     : https://prove2.me/theorems/9e9c7056-f331-4b51-8707-261211d129dd
-- title:
--   Scal Rel Rep Free: sg move
-- statement:
--   The Scal Rel Rep Free construction uses the sg move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L141-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L141-L160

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

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.sg_move (h : DC Λ F y y' n m) (a b : S.V) (al al' : E) :
    SgRel F y (n.symm a) (n.symm b) al al' ↔ SgRel F y' a b al al' := by sorry
