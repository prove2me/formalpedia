-- Prove2me | Theorems.hex_58.hex_b6.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_symm_mem_of_maps
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.symm_mem_of_maps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:09.467749+00:00
-- url     : https://prove2.me/theorems/58b6919b-3fc7-525d-b36d-1dfb7767b109
-- title:
--   Unitary Group Mass Formula: symm mem of maps
-- statement:
--   The Unitary Group Mass Formula construction uses the symm mem of maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L15-L31

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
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
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.symm_mem_of_maps {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (n : V ≃ₗ[K] V) (U : Submodule K V) (h : ∀ x ∈ U, n x ∈ U) : ∀ x ∈ U, n.symm x ∈ U := by sorry
