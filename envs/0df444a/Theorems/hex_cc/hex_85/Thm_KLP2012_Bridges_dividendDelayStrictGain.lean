-- Prove2me | Theorems.hex_cc.hex_85.Thm_KLP2012_Bridges_dividendDelayStrictGain
-- name    : KLP2012.Bridges.dividendDelayStrictGain
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:30:16.617562+00:00
-- url     : https://prove2.me/theorems/cc8545cb-f4fc-5930-a0c7-a5438436c097
-- title:
--   A large-probability trial interval yields a strict improvement from delaying dividends
-- statement:
--   The continuation gain is nonnegative on the complement and exceeds the maximal foregone cash on average when both reserves stay in a neighborhood with marginal continuation value greater than one.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.dividendDelayStrictGain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ℝ → ℝ) (z : Ω → ℝ) (a b h : ℝ) (hh : 0<h)
    (hSlope : ∀ y∈Icc a b, HasDerivAt u (deriv u y) y ∧ 1+h≤deriv u y)
    (q δ t : ℝ) (hδ : 0<δ) (ht : 0<t)
    (C D E : Ω → ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hWin : 1 < (P.real G)*Real.exp (-q*t)*(1+h))
    (hCI : Integrable C P) (hDI : Integrable D P) (hEI : Integrable E P)
    (hCost : (∫ ω,C ω ∂P) ≤ δ*t)
    (hMono : ∀ ω, E ω≤D ω)
    (hGood : ∀ ω∈G,z ω-δ*t∈Icc a b ∧ z ω∈Icc a b ∧
      D ω-E ω=Real.exp (-q*t)*(u (z ω)-u (z ω-δ*t))) :
    (∫ ω,C ω ∂P)+(∫ ω,E ω ∂P) < ∫ ω,D ω ∂P  := by sorry
