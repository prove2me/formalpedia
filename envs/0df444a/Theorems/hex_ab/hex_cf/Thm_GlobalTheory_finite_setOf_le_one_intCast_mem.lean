-- Prove2me | Theorems.hex_ab.hex_cf.Thm_GlobalTheory_finite_setOf_le_one_intCast_mem
-- name    : GlobalTheory.finite_setOf_le_one_intCast_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:23.750008+00:00
-- url     : https://prove2.me/theorems/abcf69e4-2afd-41ca-a951-66707effc0e7
-- title:
--   Global Theory: finite set Of le one int Cast mem
-- statement:
--   The Global Theory construction uses the finite set Of le one int Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPower.lean#L22-L45

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule

theorem GlobalTheory.finite_setOf_le_one_intCast_mem (A K : Type) [CommRing A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] (M : ℤ) (hM : M ≠ 0) :
    {N : Submodule A K | N ≤ 1 ∧ (M : K) ∈ N}.Finite := by sorry
