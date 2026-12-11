-- Prove2me | Theorems.hex_d0.hex_b7.Thm_Mata2024_lemma3_7
-- name    : Mata2024.lemma3_7
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:21:12.97911+00:00
-- url     : https://prove2.me/theorems/d0b73df8-3074-5000-b97c-a7c75505b3f0
-- title:
--   Lemma 3.7: generator equation inside and at candidate
-- statement:
--   The selected value admits compatible derivative representatives giving the discounted generator equation with running payoff on the positive interval including the positive upper endpoint. Above it the representatives are one and zero.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Lemma 3.7, equations (3.17)–(3.19).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem lemma3_7 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
  let b := candidate M (q+r) r β w;
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w);
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x ∈ Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x = 0) ∧
      (∀ x > b, d x = 1 ∧ e x = 0) := by
  sorry

end Mata2024
