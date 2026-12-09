-- Prove2me | Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
-- name    : Noba2021.Bridges.nestedBarrierCashOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:43:51.234738+00:00
-- url     : https://prove2.me/theorems/8cd67e60-a570-5ddb-af4b-f8403a5a292c
-- title:
--   Smaller barrier widths give larger cumulative cash paths
-- statement:
--   Combine regulator increment comparison with the exact upper and lower initial clipping amounts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.nestedBarrierCashOrder {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x : ℝ) (ha : Eligible M a) (hab : a ≤ b) :
    let π := barrier M a x
    let ρ := barrier M b x
    ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω-ρ.L t ω) ∧
      Monotone (fun t => π.R t ω-ρ.R t ω) ∧
      ∀ t, ρ.L t ω ≤ π.L t ω ∧ ρ.R t ω ≤ π.R t ω ∧
        0 ≤ reserve M x ρ t ω-reserve M x π t ω ∧
        reserve M x ρ t ω-reserve M x π t ω ≤ b-a := by sorry
