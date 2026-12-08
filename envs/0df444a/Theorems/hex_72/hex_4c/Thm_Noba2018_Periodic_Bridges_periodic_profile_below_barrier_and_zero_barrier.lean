-- Prove2me | Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
-- name    : Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:33.504479+00:00
-- url     : https://prove2.me/theorems/724cf7bb-52e1-59f8-a514-9e6771e6f516
-- title:
--   Periodic dividend profile below and at a zero barrier
-- statement:
--   The formal periodic dividend profile simplifies below the barrier and at zero barrier using only the two-discount scale convolution.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ)
    (hVneg : ∀ y < 0, V y = 0)
    (hConv : ∀ x : ℝ, V x-W x = r*convolution W V 0 x)
    (b x : ℝ) :
    (x ≤ b → profile L q r W V b x = r*W x/(phi L (q+r)*g L q r W b)) ∧
    (b = 0 → profile L q r W V b x =
      r*(V x-r*W 0*Wbar V x)/(phi L (q+r)*(phi L (q+r)-r*W 0)) -
        r*Wdouble V x) := by sorry
