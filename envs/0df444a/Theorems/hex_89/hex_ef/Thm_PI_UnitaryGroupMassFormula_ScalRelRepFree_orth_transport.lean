-- Prove2me | Theorems.hex_89.hex_ef.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_transport
-- name    : PI.UnitaryGroupMassFormula.ScalRelRepFree.orth_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:50:38.321972+00:00
-- url     : https://prove2.me/theorems/89efd309-b293-460a-9771-50a7728b4b12
-- title:
--   Scal Rel Rep Free: orth transport
-- statement:
--   The Scal Rel Rep Free construction uses the orth transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarRelationReflexive/MapMemSupThree.lean#L39-L48

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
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

theorem PI.UnitaryGroupMassFormula.ScalRelRepFree.orth_transport {φ : S.V ≃ₗ[E] S.V} (hφ : φ ∈ Formalism.HermitianLatticesTheory.isom S.hT) {U U' : Submodule E S.V}
    (hU : ∀ v, v ∈ U' ↔ φ.symm v ∈ U) (w : S.V) : w ∈ orth S U' ↔ φ.symm w ∈ orth S U := by sorry
