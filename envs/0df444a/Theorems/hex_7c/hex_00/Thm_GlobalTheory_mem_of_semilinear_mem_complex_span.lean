-- Prove2me | Theorems.hex_7c.hex_00.Thm_GlobalTheory_mem_of_semilinear_mem_complex_span
-- name    : GlobalTheory.mem_of_semilinear_mem_complex_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:12.561389+00:00
-- url     : https://prove2.me/theorems/7c0023cc-e533-46c9-a639-470369cb0463
-- title:
--   Global Theory: mem of semilinear mem complex span
-- statement:
--   The Global Theory construction uses the mem of semilinear mem complex span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfSemilinearMemComplexSpan.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfSemilinearMemComplexSpan.lean#L5-L35

import Mathlib
import Definitions.hex_78.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfSemilinearMemComplexSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mem_of_semilinear_mem_complex_span : ∀ {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] [Finite ι] (σ : K →+* ℂ) (j : V →ₛₗ[σ] W) (b : Module.Basis ι K V), LinearIndependent ℂ (fun k => j (b k)) → ∀ (U : Submodule K V) (x : V), j x ∈ Submodule.span ℂ (j '' (U : Set V)) → x ∈ U := by sorry
