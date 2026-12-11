-- Prove2me | Theorems.hex_69.hex_ef.Thm_Mata2024_lemma3_8
-- name    : Mata2024.lemma3_8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:21:25.491579+00:00
-- url     : https://prove2.me/theorems/69efd4d0-4911-5dd1-ae54-f81e2b546a7d
-- title:
--   Lemma 3.8: generator inequality above candidate
-- statement:
--   The selected value admits common verification representatives giving harmonicity up to the positive upper barrier and nonpositive discounted generator plus running reward strictly above it.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.8, equations (3.20)–(3.22).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_8 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x ∈ Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x = 0) ∧
      (∀ x > b, d x = 1 ∧ e x = 0 ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) := by
  sorry

end Mata2024
