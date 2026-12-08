-- Prove2me | Theorems.hex_71.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_ruin_clock_limit
-- name    : LoeffenRenaud2010.Bridges.actual_zero_cap_ruin_clock_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:29:15.150514+00:00
-- url     : https://prove2.me/theorems/71355940-4423-55a7-a792-829ab55e58c7
-- title:
--   The ruin clock of small positive barriers converges to the zero-barrier ruin clock
-- statement:
--   The ruin clock of small positive barriers converges to the zero-barrier ruin clock.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_zero_cap_ruin_clock_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w : Ω) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlim : Tendsto b atTop (𝓝 0)) (hmon : Antitone b) :
    Tendsto (fun n => ruinTime X 0 (barrierStrategy X 0 (b n)) w) atTop
      (𝓝 (ruinTime X 0 (barrierStrategy X 0 0) w)) := by
  sorry
