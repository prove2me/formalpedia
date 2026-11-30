-- Prove2me | Theorems.hex_4a.hex_be.Thm_GlobalTheory_OntoLinAlg_op_mem_orth
-- name    : GlobalTheory.OntoLinAlg.op_mem_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:32.107542+00:00
-- url     : https://prove2.me/theorems/4abe66fa-5754-51bb-a174-276edad03e06
-- title:
--   Onto Lin Alg: op mem orth
-- statement:
--   The Onto Lin Alg construction uses the op mem orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfMemBoth.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfMemBoth.lean#L20-L27

import Mathlib
import Definitions.hex_41.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_DecompOfNormalStatement
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.OntoLinAlg
open Formalism.IndefR.U2
variable {I A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]

theorem GlobalTheory.OntoLinAlg.op_mem_orth {θ : A →ₗ[ℂ] B} {op : I → Module.End ℂ A} {opB : I → Module.End ℂ B}
    (hI : Intw θ op opB) (hA : AdjClosed op) (i : I) {v : A} (hv : v ∈ (LinearMap.ker θ)ᗮ) :
    op i v ∈ (LinearMap.ker θ)ᗮ := by sorry
