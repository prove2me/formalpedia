-- Prove2me | Theorems.hex_88.hex_66.Thm_RefractedLevy2010_Bridges_integrableTailLimitZero
-- name    : RefractedLevy2010.Bridges.integrableTailLimitZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:04:58.888419+00:00
-- url     : https://prove2.me/theorems/88663af5-8c45-58b3-80c1-75c0d2362975
-- title:
--   An integrable function with a finite limit at infinity has limit zero
-- statement:
--   An integrable function with a finite limit at infinity has limit zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.integrableTailLimitZero (f : ℝ → ℝ) (b L : ℝ) (hI : IntegrableOn f (Ioi b))
    (hL : Tendsto f atTop (𝓝 L)) : L=0  := by sorry
