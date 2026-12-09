-- Prove2me | Theorems.hex_c2.hex_00.Thm_Noba2021_Bridges_stieltjesInjectionChordLimitAE
-- name    : Noba2021.Bridges.stieltjesInjectionChordLimitAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:40.843843+00:00
-- url     : https://prove2.me/theorems/c200df8a-ddb4-544d-b6ec-440bda3d10de
-- title:
--   The weighted injection correction converges at almost every actual injection time
-- statement:
--   Use the lower reserve contact and positivity of the shrinking regulator cell to recover the jump secant or smooth boundary derivative.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesInjectionChordLimitAE (R : StieltjesFunction ℝ) (Y w d : ℝ → ℝ) (q β T : ℝ)
    (hT : 0<T)
    (hD : Continuous d) (hw : ∀ x, HasDerivAt w (d x) x)
    (hC : ∀ᵐ s ∂(R.measure),Y s=0)
    (hY : ∀ s, ContinuousWithinAt Y (Ici s) s) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    let l (n : ℕ) (s : ℝ) := (k n s:ℝ)*δ n
    let u (n : ℕ) (s : ℝ) := ((k n s:ℝ)+1)*δ n
    let y (n : ℕ) (s : ℝ) := Y (u n s)
    let r (n : ℕ) (s : ℝ) := R (u n s)-R (l n s)
    let j (s : ℝ) := R s-Function.leftLim R s
    ∀ᵐ s ∂(R.measure).restrict (Ioc 0 T),
      Tendsto (fun n => Real.exp (-q*u n s)*((w (y n s)-w (y n s-r n s))/r n s-β)) atTop
        (𝓝 (Real.exp (-q*s)*((if j s=0 then d 0 else (w 0-w (-j s))/(j s))-β))) := by sorry
