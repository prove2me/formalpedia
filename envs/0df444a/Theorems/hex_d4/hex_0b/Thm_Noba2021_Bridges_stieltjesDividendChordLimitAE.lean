-- Prove2me | Theorems.hex_d4.hex_0b.Thm_Noba2021_Bridges_stieltjesDividendChordLimitAE
-- name    : Noba2021.Bridges.stieltjesDividendChordLimitAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:36:04.043099+00:00
-- url     : https://prove2.me/theorems/d40bee54-4485-5bf5-a60f-43a7d4912dc6
-- title:
--   The weighted dividend correction vanishes at almost every actual dividend time
-- statement:
--   The reserve is at its upper contact, the other regulator has no jump, and the shrinking dividend cell is positively charged.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_75.hex_a8.Thm_Noba2021_Bridges_discountedAffineDividendChordVanishes
import Theorems.hex_1a.hex_b8.Thm_Noba2021_Bridges_uniformGridCellMassPositiveAE
import Theorems.hex_5b.hex_81.Thm_Noba2021_Bridges_uniformGridRegulatorCellChord
import Theorems.hex_e3.hex_47.Thm_Noba2021_Bridges_uniformTimeGridEndpointLimits
import Theorems.hex_85.hex_dd.Thm_Noba2021_Bridges_stieltjesSingularOtherJumpZeroAE
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesDividendChordLimitAE (A B : StieltjesFunction ℝ) (Y w : ℝ → ℝ) (a b q T : ℝ)
    (hT : 0<T) (hab : a<b)
    (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (hSing : A.measure ⟂ₘ B.measure)
    (hC : ∀ᵐ s ∂A.measure, Y s=b)
    (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) (s : ℝ) := (k n s:ℝ)*δ n
    let u (n : ℕ) (s : ℝ) := ((k n s:ℝ)+1)*δ n
    let y (n : ℕ) (s : ℝ) := Y (u n s)
    let p (n : ℕ) (s : ℝ) := A (u n s)-A (l n s)
    let r (n : ℕ) (s : ℝ) := B (u n s)-B (l n s)
    ∀ᵐ s ∂A.measure.restrict (Ioc 0 T),
      Tendsto (fun n => Real.exp (-q*u n s)*
        (1-(w (y n s+p n s-r n s)-w (y n s-r n s))/p n s)) atTop (𝓝 0) := by sorry
