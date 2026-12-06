-- Prove2me | Theorems.hex_81.hex_62.Thm_GlobalTheory_T_traceOnInvariantSubmodule_iSup_eq_sum
-- name    : GlobalTheory.T.traceOnInvariantSubmodule_iSup_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:07:46.023475+00:00
-- url     : https://prove2.me/theorems/8162bc74-635e-5bde-9c3d-2d108120d5f8
-- title:
--   T: trace On Invariant Submodule i Sup eq sum
-- statement:
--   The T construction uses the trace On Invariant Submodule i Sup eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOnInvariantSubmoduleISupEqSumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOnInvariantSubmoduleISupEqSumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOnInvariantSubmoduleISupEqSum
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_0d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOnInvariantSubmoduleISupEqSumStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.traceOnInvariantSubmodule_iSup_eq_sum : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ι : Type) [Fintype ι] (M : ι → Submodule ℂ V) (L : V →ₗ[ℂ] V), iSupIndep M → (∀ i, FiniteDimensional ℂ (M i)) → (∀ i, ∀ v ∈ M i, L v ∈ M i) → trOn (⨆ i, M i) L = ∑ i, trOn (M i) L := by sorry
