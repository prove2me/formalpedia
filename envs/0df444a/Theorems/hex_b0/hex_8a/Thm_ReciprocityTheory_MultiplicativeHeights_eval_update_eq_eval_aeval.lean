-- Prove2me | Theorems.hex_b0.hex_8a.Thm_ReciprocityTheory_MultiplicativeHeights_eval_update_eq_eval_aeval
-- name    : ReciprocityTheory.MultiplicativeHeights.eval_update_eq_eval_aeval
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:04:06.033517+00:00
-- url     : https://prove2.me/theorems/b08adc9c-9d1b-5039-8697-f0b097e0ffa9
-- title:
--   Multiplicative Heights: eval update eq eval aeval
-- statement:
--   The Multiplicative Heights construction uses the eval update eq eval aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SphereTorusB.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SphereTorusB.lean#L17-L31

import Definitions.hex_3f.hex_a9.Def_ReciprocityTheory_SemistableReduction_SphereTorusA
import Definitions.hex_39.hex_63.Def_ReciprocityTheory_SemistableReduction_SphereTorusB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory

theorem ReciprocityTheory.MultiplicativeHeights.eval_update_eq_eval_aeval {ι : Type*} [DecidableEq ι] (w : ι → ℂ) (i : ι) (z : ℂ)
    (f : MvPolynomial ι ℂ) :
    MvPolynomial.eval (Function.update w i z) f =
      (MvPolynomial.aeval (fun j => if j = i then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (w j)) f).eval z := by sorry
