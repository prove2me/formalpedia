-- Prove2me | Theorems.hex_8b.hex_8d.Thm_RefractedLevy2010_Bridges_tiltedScaleRatios
-- name    : RefractedLevy2010.Bridges.tiltedScaleRatios
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:59.176791+00:00
-- url     : https://prove2.me/theorems/8b8dcf46-5412-528e-93be-d2ca59e812d6
-- title:
--   Ratios of a positively tilted scale at fixed spatial shifts
-- statement:
--   Divide the tilted scale values converging to their shared positive limit. Monotonicity also gives a uniform one-sided exponential bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Filter Set
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.tiltedScaleRatios (W : ℝ → ℝ) (p L : ℝ) (hL : 0 < L)
    (hLim : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x)) :
    (∀ c : ℝ, Tendsto (fun x : ℝ => W (x-c)/W x) atTop (𝓝 (Real.exp (-p*c)))) ∧
    (∀ x c : ℝ, 0 ≤ c → 0 < W x → W (x-c)/W x ≤ Real.exp (-p*c))  := by sorry
