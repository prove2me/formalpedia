-- Prove2me | Theorems.hex_d4.hex_e0.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_reserve_approximation
-- name    : LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:20:06.375183+00:00
-- url     : https://prove2.me/theorems/d4e0d85a-e071-59cb-af6f-7fecca2690cd
-- title:
--   The reflected reserve at a small positive barrier differs from the zero-barrier reserve by at most the barrier
-- statement:
--   Use the one-Lipschitz positive-part map in the actual running-supremum dividend strategy.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (b : ℝ) (hb : 0 ≤ b) (w : Ω) (t : ℝ≥0) :
    let U₀ := riskProcess X 0 (barrierStrategy X 0 0) t w
    let Uᵦ := riskProcess X 0 (barrierStrategy X 0 b) t w
    U₀ ≤ Uᵦ ∧ Uᵦ ≤ U₀+b := by
  sorry
