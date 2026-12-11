-- Prove2me | Theorems.hex_7d.hex_24.Thm_Mata2024_lemma3_5
-- name    : Mata2024.lemma3_5
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:20:39.388429+00:00
-- url     : https://prove2.me/theorems/7d24219c-461d-5df1-a653-461dc5f196fe
-- title:
--   Lemma 3.5: candidate derivative and smooth fit
-- statement:
--   The selected value is continuously differentiable away from zero. For a zero candidate its derivative is one on positive reserves. For a positive candidate the interpolated reflected passage expression gives the derivative at all nonzero reserves and is one at the candidate.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.5, equations (3.14)–(3.16).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_5 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    Continuous f ∧ ContinuousOn (deriv f) (Ioi 0) ∧
    (∀ x < 0, HasDerivAt f β x) ∧
    (b = 0 → ∀ x > 0, HasDerivAt f 1 x) ∧
    (0 < b → ∃ p ∈ Icc (0 : ℝ) 1,
      mixedG M (q+r) r β b p w b = 1 ∧
      ∀ x ≠ 0, HasDerivAt f (mixedG M (q+r) r β b p w x) x) := by
  sorry

end Mata2024
