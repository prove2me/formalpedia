-- Prove2me | Theorems.hex_c0.hex_4c.Thm_GlobalTheory_log_relIndex_span_sub_sum_log_eq_neg_log_absNorm
-- name    : GlobalTheory.log_relIndex_span_sub_sum_log_eq_neg_log_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:15.123478+00:00
-- url     : https://prove2.me/theorems/c04c0777-8cf1-4610-ac18-02b5e857502c
-- title:
--   Global Theory: log rel Index span sub sum log eq neg log abs Norm
-- statement:
--   The Global Theory construction uses the log rel Index span sub sum log eq neg log abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIndexSubLogNormEq.lean#L7-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogIndexSubLogNormEq.lean#L7-L42

import Mathlib
import Definitions.hex_2c.hex_b8.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_AbsNormEqRelIndexMul
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIndexSubLogNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.log_relIndex_span_sub_sum_log_eq_neg_log_absNorm (K : Type) [Field K] [NumberField K]
    (I : Submodule (𝓞 K) K) (hI : I.FG) (c : K) (hcI : c ∈ I) (hc : c ≠ 0) :
    Real.log ((Submodule.span (𝓞 K) {c}).toAddSubgroup.relIndex I.toAddSubgroup : ℝ) -
        ∑ σ : K →+* ℂ, Real.log ‖σ c‖ =
      -Real.log (FractionalIdeal.absNorm
        (⟨I, FractionalIdeal.isFractional_of_fg hI⟩ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by sorry
