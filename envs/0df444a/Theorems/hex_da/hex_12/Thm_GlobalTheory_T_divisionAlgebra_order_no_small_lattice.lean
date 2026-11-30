-- Prove2me | Theorems.hex_da.hex_12.Thm_GlobalTheory_T_divisionAlgebra_order_no_small_lattice
-- name    : GlobalTheory.T.divisionAlgebra_order_no_small_lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:11.902394+00:00
-- url     : https://prove2.me/theorems/da12b268-bab4-4c40-9779-79828e96a82f
-- title:
--   T: division Algebra order no small lattice
-- statement:
--   The T construction uses the division Algebra order no small lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLatticeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionAlgebraOrderNoSmallLatticeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ff.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionAlgebraOrderNoSmallLattice
import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionAlgebraOrderNoSmallLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.divisionAlgebra_order_no_small_lattice : ∀ (B : Type) [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (O : Type) [Ring O] (ι : O →+* B), (∀ x : B, x ≠ 0 → IsUnit x) → Function.Injective ι → Submodule.span ℚ (Set.range ι) = ⊤ → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : O →+* Module.End ℤ X), Module.finrank ℤ X < Module.finrank ℚ B → Module.finrank ℤ X = 0 := by sorry
