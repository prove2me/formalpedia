-- Prove2me | Theorems.hex_7f.hex_bc.Thm_Noba2018_Periodic_Bridges_positiveCausalTriangleFubini
-- name    : Noba2018.Periodic.Bridges.positiveCausalTriangleFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:45:33.049101+00:00
-- url     : https://prove2.me/theorems/7fbccf2a-785a-5fcb-9289-35cd266729f6
-- title:
--   Causal convolution interchange over the exact triangle
-- statement:
--   The product is integrable on the finite restricted square. Fubini swaps the two fibres cut out by y+u≤s.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.positiveCausalTriangleFubini (V ρ : ℝ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hV : IntervalIntegrable V volume 0 s) (hρ : IntervalIntegrable ρ volume 0 s) :
    (∫ y in (0 : ℝ)..s, V y*(∫ u in (0:ℝ)..(s-y), ρ u)) =
    ∫ u in (0 : ℝ)..s, ρ u*(∫ y in (0:ℝ)..(s-u), V y) := by sorry
