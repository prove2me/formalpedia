-- Prove2me | Theorems.hex_d1.hex_1f.Thm_Noba2018_Periodic_forwardWaitZeroDriftCash
-- name    : Noba2018.Periodic.forwardWaitZeroDriftCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:41:30.000678+00:00
-- url     : https://prove2.me/theorems/d11f6d4b-99a4-5bee-8a8f-914a199a1084
-- title:
--   Expected dividends from deterministic drift and forward waiting times
-- statement:
--   Apply Tonelli to the interval partition and use the exact residual waiting-time distribution of the observation clock.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_60.hex_a5.Thm_Noba2018_Periodic_randomGapCashTonelli
import Theorems.hex_40.hex_0e.Thm_Noba2018_Periodic_orderedClockGapPartition
import Theorems.hex_21.hex_26.Thm_Noba2018_Periodic_nextObservationWaitLaw
import Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment
import Theorems.hex_a7.hex_b5.Thm_Noba2018_Periodic_forwardWaitDiscountIntegral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.forwardWaitZeroDriftCash {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (r q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hCount : ∀ ω n t, T n ω ≤ t ↔ n < count T t ω) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-q*(T n ω : ℝ))*((T n ω : ℝ) -
        (match n with | 0 => 0 | j+1 => (T j ω : ℝ)))) ∂P) =
      ENNReal.ofReal (r/(q+r)/q) := by sorry
