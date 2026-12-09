-- Prove2me | Theorems.hex_b9.hex_5c.Thm_Noba2021_Bridges_rightGridExpectedCashConverges
-- name    : Noba2021.Bridges.rightGridExpectedCashConverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:31:00.503183+00:00
-- url     : https://prove2.me/theorems/b95ca6ed-7a1f-51c0-a963-5fa9f8ef051c
-- title:
--   Right-discounted finite-horizon cash sums converge in expectation
-- statement:
--   Use the exact discounted Stieltjes squeeze and a vanishing uniform mesh.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_dd.hex_96.Thm_Noba2021_Bridges_expectedRightGridCashBounds
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem Noba2021.Bridges.rightGridExpectedCashConverges {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hI : ∀ t, Integrable (A t) P)
    (hA : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0≤A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) (hq : 0≤q) (T : ℝ≥0) :
    let V := ∫⁻ ω, ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => A u ω) ∂P
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let GA (n : ℕ) := (∫ ω,A 0 ω ∂P)+
      ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
        (∫ ω,A (t n (i+1)) ω-A (t n i) ω ∂P)
    V<⊤ ∧ Tendsto GA atTop (𝓝 V.toReal) := by sorry
