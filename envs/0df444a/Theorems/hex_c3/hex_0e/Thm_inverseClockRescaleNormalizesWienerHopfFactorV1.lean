-- Prove2me | Theorems.hex_c3.hex_0e.Thm_inverseClockRescaleNormalizesWienerHopfFactorV1
-- name    : inverseClockRescaleNormalizesWienerHopfFactorV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T21:57:29.258202+00:00
-- url     : https://prove2.me/theorems/c30edbb2-80e8-5389-9577-8d0dd029f452
-- title:
--   Normalizing the actual Wiener–Hopf factor by rescaling its ladder clock
-- statement:
--   If the true complex bivariate ladder exponent has Wiener–Hopf product c times the underlying exponent, a clock whose inverse at r is the old inverse at r/c has normalized factor κ/c and leaves a pure spatial power unchanged apart from its positive coefficient.
-- source:
--   Kyprianou (2006), Chapter 6 normalization and Exercise 7.4.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem inverseClockRescaleNormalizesWienerHopfFactorV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (κ κd : ℂ → ℂ → ℂ) (Ψ : ℝ → ℂ) (c : NNReal) (hc : 0 < c)
    (hInv : ∀ (t : NNReal) (w : Ω), inverseLocalTime (fun r z => c*L r z) t w =
      inverseLocalTime L (t/c) w)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((t.untopD 0:NNReal):ℝ):ℂ) -
           b * (↑(runningMaximum X (t.untopD 0) w):ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*κ a b))
    (hWH : ∀ θ : ℝ,
      κ 0 (-(Complex.I*(θ:ℂ))) * κd 0 (Complex.I*(θ:ℂ)) = ((c:ℝ):ℂ) * Ψ θ)
    (A p : ℝ) (hA : 0 < A)
    (hPower : ∀ z : ℝ, 0 < z → (κ 0 (z:ℂ)).re = A*z^p) :
    let L' (t : NNReal) (w : Ω) := c*L t w
    let κ' (a b : ℂ) := κ a b / ((c:ℝ):ℂ)
    (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L' r w
          if t = ⊤ then (0:ℂ) else Complex.exp
            (-a * (↑((t.untopD 0:NNReal):ℝ):ℂ) -
             b * (↑(runningMaximum X (t.untopD 0) w):ℂ)) ∂P) =
          Complex.exp (-(↑(r:ℝ):ℂ)*κ' a b)) ∧
      (∀ θ : ℝ, κ' 0 (-(Complex.I*(θ:ℂ))) * κd 0 (Complex.I*(θ:ℂ)) = Ψ θ) ∧
      0 < A/(c:ℝ) ∧ ∀ z : ℝ, 0 < z → (κ' 0 (z:ℂ)).re = (A/(c:ℝ))*z^p := by sorry
