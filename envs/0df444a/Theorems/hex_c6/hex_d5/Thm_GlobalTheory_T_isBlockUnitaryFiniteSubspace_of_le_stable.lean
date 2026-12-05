-- Prove2me | Theorems.hex_c6.hex_d5.Thm_GlobalTheory_T_isBlockUnitaryFiniteSubspace_of_le_stable
-- name    : GlobalTheory.T.isBlockUnitaryFiniteSubspace_of_le_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:34:36.508822+00:00
-- url     : https://prove2.me/theorems/c6d5992e-a555-508f-9fdb-ac3abeeb1d2f
-- title:
--   T: is Block Unitary Finite Subspace of le stable
-- statement:
--   The T construction uses the is Block Unitary Finite Subspace of le stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceOfLeStableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceOfLeStableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_64.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceOfLeStable
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_29.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceOfLeStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isBlockUnitaryFiniteSubspace_of_le_stable : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ U U' : Submodule ℂ M, UnitOn s F U → U' ≤ U → (∀ a b, s a = s b → ∀ u ∈ U', F a b u ∈ U') → UnitOn s F U' := by sorry
