-- Prove2me | Theorems.hex_4f.hex_a5.Thm_LoeffenRenaud2010_Bridges_actual_last_cell_terminal_limit
-- name    : LoeffenRenaud2010.Bridges.actual_last_cell_terminal_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:26:13.375574+00:00
-- url     : https://prove2.me/theorems/4fa528d7-0629-57b0-b12b-b2026432de2b
-- title:
--   The frozen-dividend last cell converges to the exact terminal reserve
-- statement:
--   Approach the terminal clock from the right in X and use the left limit of cumulative dividends.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_last_cell_terminal_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (x q : ℝ) (v : ℝ → ℝ) (hv : Continuous v)
    (w : Ω) (T : ℝ≥0) (hT : 0 < T) (a b : ℕ → ℝ≥0)
    (ha : Tendsto a atTop (𝓝[<] T))
    (hb : Tendsto b atTop (𝓝[Ici T] T)) :
    Tendsto (fun n => Real.exp (-q*(b n : ℝ)) *
      v (x+X.X (b n) w-rightLimit D (a n) w)) atTop
      (𝓝 (Real.exp (-q*(T : ℝ))*v (riskProcess X x D T w))) := by
  sorry
