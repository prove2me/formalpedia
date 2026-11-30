-- Prove2me | Theorems.hex_99.hex_58.Thm_GlobalTheory_T_not_mem_half_lattice_of_odd_multiplier
-- name    : GlobalTheory.T.not_mem_half_lattice_of_odd_multiplier
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:02.543373+00:00
-- url     : https://prove2.me/theorems/99586ce0-88cd-57a0-add8-9e4337820855
-- title:
--   T: not mem half lattice of odd multiplier
-- statement:
--   The T construction uses the not mem half lattice of odd multiplier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemHalfLatticeOfOddMultiplierStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotMemHalfLatticeOfOddMultiplierStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ed.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemHalfLatticeOfOddMultiplier
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_51.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotMemHalfLatticeOfOddMultiplierStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.not_mem_half_lattice_of_odd_multiplier : ∀ (L : PeriodPair) (α a : ℂ) (S : Finset ℂ), α ≠ 0 → MulStable L α → IsKerReps L α S → Even S.card → α * a ∈ L.lattice → 2 * a ∈ L.lattice → a ∈ L.lattice := by sorry
