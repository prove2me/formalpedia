-- Prove2me | Theorems.hex_a1.hex_6c.Thm_GlobalTheory_T_isBlockUnitaryFiniteSubspace_map_intertwiner
-- name    : GlobalTheory.T.isBlockUnitaryFiniteSubspace_map_intertwiner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:34:38.67561+00:00
-- url     : https://prove2.me/theorems/a16cc634-6d60-573c-a106-0583f0b480bf
-- title:
--   T: is Block Unitary Finite Subspace map intertwiner
-- statement:
--   The T construction uses the is Block Unitary Finite Subspace map intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceMapIntertwinerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceMapIntertwinerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_62.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceMapIntertwiner
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceMapIntertwinerStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.T.isBlockUnitaryFiniteSubspace_map_intertwiner : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (M' : Type) [AddCommGroup M'] [Module ℂ M'] (F' : ι → ι → Module.End ℂ M') (f : M →ₗ[ℂ] M') (U : Submodule ℂ M), (∀ a b, s a = s b → ∀ x ∈ U, f (F a b x) = F' a b (f x)) → UnitOn s F U → UnitOn s F' (U.map f) := by sorry
