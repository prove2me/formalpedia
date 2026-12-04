-- Prove2me | Theorems.hex_d6.hex_ff.Thm_GlobalTheory_T_exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor
-- name    : GlobalTheory.T.exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:13.887748+00:00
-- url     : https://prove2.me/theorems/d6ff9fa8-b780-5761-b236-0e4d99a35c84
-- title:
--   T: exists le mem pow of mul mem pow of non Zero Divisor
-- statement:
--   The T construction uses the exists le mem pow of mul mem pow of non Zero Divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_20.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisor
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_a6.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_le_mem_pow_of_mul_mem_pow_of_nonZeroDivisor : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (m : Ideal A) (δ : A), (∀ a, δ * a = 0 → a = 0) → ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ ∀ a, δ * a ∈ m ^ k → a ∈ m ^ j := by sorry
