-- Prove2me | Theorems.hex_c6.hex_0c.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_deficit_limit
-- name    : LoeffenRenaud2010.Bridges.actual_avram_no_dividend_deficit_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:51:08.74893+00:00
-- url     : https://prove2.me/theorems/c60c1e14-0378-567e-9f00-d1d84c7d2672
-- title:
--   The uncontrolled discounted deficit is integrable and vanishes at large capital
-- statement:
--   The uncontrolled discounted deficit is integrable and vanishes at large capital.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_no_dividend_deficit_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    (∀ x ≥ (0 : ℝ), Integrable
      (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) ∧
    Tendsto (fun x : ℝ => ∫ w,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P) atTop (𝓝 0) := by
  sorry
