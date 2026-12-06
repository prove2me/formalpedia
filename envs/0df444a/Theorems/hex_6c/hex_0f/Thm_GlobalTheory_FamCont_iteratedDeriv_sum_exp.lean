-- Prove2me | Theorems.hex_6c.hex_0f.Thm_GlobalTheory_FamCont_iteratedDeriv_sum_exp
-- name    : GlobalTheory.FamCont.iteratedDeriv_sum_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:16:47.280517+00:00
-- url     : https://prove2.me/theorems/6c0f56fc-093c-5b3c-a84e-5803fcc8f6e2
-- title:
--   Fam Cont: iterated Deriv sum exp
-- statement:
--   The Fam Cont construction uses the iterated Deriv sum exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientContinuous.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChamberCoefficientContinuous.lean#L37-L54

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.FamCont

theorem GlobalTheory.FamCont.iteratedDeriv_sum_exp {ι : Type} (s : Finset ι) (e c : ι → ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => ∑ i ∈ s, e i * Complex.exp (c i * t)) =
      fun t : ℝ => ∑ i ∈ s, e i * c i ^ n * Complex.exp (c i * (t : ℂ)) := by sorry
