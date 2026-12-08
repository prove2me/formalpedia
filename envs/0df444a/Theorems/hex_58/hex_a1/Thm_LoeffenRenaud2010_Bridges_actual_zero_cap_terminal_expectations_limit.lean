-- Prove2me | Theorems.hex_58.hex_a1.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_terminal_expectations_limit
-- name    : LoeffenRenaud2010.Bridges.actual_zero_cap_terminal_expectations_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:52:41.133696+00:00
-- url     : https://prove2.me/theorems/58a1c07c-7f7d-52c4-8d08-3c7065dbc1ff
-- title:
--   Actual affine terminal expectations converge at the zero barrier
-- statement:
--   Apply the uniform integrable actual-jump envelope to the convergent stopped reserve payoffs as positive barriers decrease to zero.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_zero_cap_terminal_expectations_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hmon : Antitone b) (hbT : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, LoeffenRenaud2010.discountedTerminal X q 0 S K (barrierStrategy X 0 (b n)) w ∂P)
      atTop (𝓝 (∫ w, LoeffenRenaud2010.discountedTerminal X q 0 S K (barrierStrategy X 0 0) w ∂P)) := by
  sorry
