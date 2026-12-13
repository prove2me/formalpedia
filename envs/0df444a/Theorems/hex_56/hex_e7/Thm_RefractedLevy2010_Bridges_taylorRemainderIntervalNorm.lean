-- Prove2me | Theorems.hex_56.hex_e7.Thm_RefractedLevy2010_Bridges_taylorRemainderIntervalNorm
-- name    : RefractedLevy2010.Bridges.taylorRemainderIntervalNorm
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:29.03466+00:00
-- url     : https://prove2.me/theorems/56e7dd36-8ad1-513d-b736-f6a9e4abc1ad
-- title:
--   Bound a real Taylor remainder by the integral of its second derivative
-- statement:
--   Bound a real Taylor remainder by the integral of its second derivative.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.taylorRemainderIntervalNorm (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Ioi 0))
    (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    |F a-F b-deriv F b*(a-b)| ≤ (b-a)*(∫ z in a..b,|deriv (deriv F) z|)  := by sorry
