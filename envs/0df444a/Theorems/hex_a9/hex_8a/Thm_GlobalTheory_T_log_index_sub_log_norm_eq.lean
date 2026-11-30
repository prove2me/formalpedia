-- Prove2me | Theorems.hex_a9.hex_8a.Thm_GlobalTheory_T_log_index_sub_log_norm_eq
-- name    : GlobalTheory.T.log_index_sub_log_norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:55:39.244549+00:00
-- url     : https://prove2.me/theorems/a98a0834-5a3e-4eda-8e46-cf8f2f39770e
-- title:
--   T: log index sub log norm eq
-- statement:
--   The T construction uses the log index sub log norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIndexSubLogNormEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIndexSubLogNormEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEq
import Mathlib
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEqStatement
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

theorem GlobalTheory.T.log_index_sub_log_norm_eq : ∀ (K : Type) [Field K] [NumberField K] (I : Submodule (𝓞 K) K) (hI : I.FG) (c : K), c ∈ I → c ≠ 0 → Real.log ((Submodule.span (𝓞 K) {c}).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) - ∑ σ : K →+* ℂ, Real.log ‖σ c‖ = -Real.log (FractionalIdeal.absNorm (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by sorry
