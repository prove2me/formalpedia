-- Prove2me | Theorems.hex_63.hex_e4.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_beta
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.orth_beta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:05:49.378966+00:00
-- url     : https://prove2.me/theorems/63e49b57-760d-5c17-99cd-61dce570cd5a
-- title:
--   Scal Rel Rep Free: orth beta
-- statement:
--   The Scal Rel Rep Free construction uses the orth beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/IsScalarRefl.lean#L172-L176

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

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.orth_beta {T' : E} {β : S.V ≃ₗ[E] S.V} (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {x y : LFlag S r T'}
    (hX : (Xsp x).map (β : S.V →ₗ[E] S.V) = Xsp y) {v : S.V} (hv : v ∈ orth S (Xsp x)) :
    β v ∈ orth S (Xsp y) := by sorry
