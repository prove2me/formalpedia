-- Prove2me | Theorems.hex_52.hex_e6.Thm_GlobalTheory_relIndex_mul_periodLattice
-- name    : GlobalTheory.relIndex_mul_periodLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:51:30.651486+00:00
-- url     : https://prove2.me/theorems/52e60094-7d95-5f7a-9110-26c98052c66a
-- title:
--   Global Theory: rel Index mul period Lattice
-- statement:
--   The Global Theory construction uses the rel Index mul period Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsWeierstrassPMulOde.lean#L10-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsWeierstrassPMulOde.lean#L10-L82

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory

theorem GlobalTheory.relIndex_mul_periodLattice (L : PeriodPair) {α : ℂ} (h0 : α ≠ 0)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    (((AddSubgroup.map (AddMonoidHom.mulLeft α) L.lattice.toAddSubgroup).relIndex
      L.lattice.toAddSubgroup : ℕ) : ℝ) = ‖α‖ ^ 2 := by sorry
