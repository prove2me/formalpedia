-- Prove2me | Theorems.hex_be.hex_2f.Thm_GlobalTheory_CompanionTheory_FiniteAlgebraUnit_exists_isUnit_mem_of_forall_point
-- name    : GlobalTheory.CompanionTheory.FiniteAlgebraUnit.exists_isUnit_mem_of_forall_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:19:15.206359+00:00
-- url     : https://prove2.me/theorems/be2fa9a2-9df3-4ce0-bdcc-e0b5f9a291f2
-- title:
--   Finite Algebra Unit: exists is Unit mem of forall point
-- statement:
--   The Finite Algebra Unit construction uses the exists is Unit mem of forall point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubspaceContainsUnit.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubspaceContainsUnit.lean#L6-L48

import Mathlib
import Definitions.hex_f5.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FiniteAlgebraUnit

theorem GlobalTheory.CompanionTheory.FiniteAlgebraUnit.exists_isUnit_mem_of_forall_point :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R]
    (U : Submodule k R), (∀ x : R →ₐ[k] k, ∃ t ∈ U, x t ≠ 0) → ∃ w ∈ U, IsUnit w := by sorry
