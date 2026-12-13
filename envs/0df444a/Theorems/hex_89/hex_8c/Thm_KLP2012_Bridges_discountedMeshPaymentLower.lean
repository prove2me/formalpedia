-- Prove2me | Theorems.hex_89.hex_8c.Thm_KLP2012_Bridges_discountedMeshPaymentLower
-- name    : KLP2012.Bridges.discountedMeshPaymentLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:50:10.11017+00:00
-- url     : https://prove2.me/theorems/898c5bbc-b0f7-5507-868c-2c743e0510a0
-- title:
--   Delayed mesh payment controls actual discounted cash
-- statement:
--   Cellwise payout at the right endpoint loses at most a factor exp(qΔ); the ceiling index covers the full original payment period.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.discountedMeshPaymentLower (l : ℝ → ℝ) (q θ h : ℝ)
    (hq : 0≤q) (hθ : 0≤θ) (hh : 0≤h) (hl : ∀ t,0≤l t)
    (hlI : ∀ a b,IntervalIntegrable l volume a b)
    (u : ℕ → ℝ) (k : ℕ) (hu : Monotone u) (hu0 : u 0=0)
    (hStop : θ≤u k) (hMesh : ∀ i<k,u (i+1)-u i≤h) :
    (∫ t in (0:ℝ)..θ,Real.exp (-q*t)*l t) ≤
      Real.exp (q*h)*(∑ i ∈ Finset.range k,
        Real.exp (-q*u (i+1))*(∫ t in u i..u (i+1),l t))  := by sorry
