-- Prove2me | Theorems.hex_b6.hex_8d.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_uue_fwd
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.uue_fwd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:05:53.892577+00:00
-- url     : https://prove2.me/theorems/b68df0b9-5732-52d9-8385-ea796cbe97c2
-- title:
--   Scal Rel Rep Free: uue fwd
-- statement:
--   The Scal Rel Rep Free construction uses the uue fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L80-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L80-L93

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

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.uue_fwd (h : DC Λ F y y' n m) {v : S.V} (hv : v ∈ UUE Λ F y) : n v ∈ UUE Λ F y' := by sorry
