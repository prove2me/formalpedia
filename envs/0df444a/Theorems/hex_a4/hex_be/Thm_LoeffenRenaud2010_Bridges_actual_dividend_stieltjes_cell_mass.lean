-- Prove2me | Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass
-- name    : LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:59:57.799878+00:00
-- url     : https://prove2.me/theorems/a4be37c1-d377-59cf-a1d3-104f2b1da425
-- title:
--   A dividend Stieltjes cell has mass equal to the difference of right dividend values
-- statement:
--   Subtract the two finite initial-interval Stieltjes masses.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Measure.MeasureSpace

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_dividend_stieltjes_cell_mass {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (w : Ω) (a b : ℝ≥0) (hab : a ≤ b) :
    (dividendMeasure D w) (Ioc (a:ℝ) (b:ℝ)) =
      ENNReal.ofReal (rightLimit D b w-rightLimit D a w) := by
  sorry
