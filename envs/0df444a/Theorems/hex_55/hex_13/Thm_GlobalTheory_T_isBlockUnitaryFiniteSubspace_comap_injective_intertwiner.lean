-- Prove2me | Theorems.hex_55.hex_13.Thm_GlobalTheory_T_isBlockUnitaryFiniteSubspace_comap_injective_intertwiner
-- name    : GlobalTheory.T.isBlockUnitaryFiniteSubspace_comap_injective_intertwiner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:34:33.295492+00:00
-- url     : https://prove2.me/theorems/55133da3-4f51-5891-8fce-800024c66146
-- title:
--   T: is Block Unitary Finite Subspace comap injective intertwiner
-- statement:
--   The T construction uses the is Block Unitary Finite Subspace comap injective intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceComapInjectiveIntertStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBlockUnitaryFiniteSubspaceComapInjectiveIntertStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceComapInjectiveIntert
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_dd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceComapInjectiveIntertStatement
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

theorem GlobalTheory.T.isBlockUnitaryFiniteSubspace_comap_injective_intertwiner : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ (M' : Type) [AddCommGroup M'] [Module ℂ M'] (F' : ι → ι → Module.End ℂ M') (f : M →ₗ[ℂ] M'), Function.Injective f → (∀ a b, s a = s b → ∀ x, f (F a b x) = F' a b (f x)) → (∀ U' : Submodule ℂ M', UnitOn s F' U' → UnitOn s F (U'.comap f)) ∧ (LocU s F' → LocU s F) := by sorry
