-- Prove2me | Theorems.hex_9a.hex_f6.Thm_RefractedLevy2010_Bridges_mittagLefflerRealSummable
-- name    : RefractedLevy2010.Bridges.mittagLefflerRealSummable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:02:13.426276+00:00
-- url     : https://prove2.me/theorems/9af623a5-bc05-5501-9d19-d0ec6d9f326c
-- title:
--   Real Mittag-Leffler defining series is summable
-- statement:
--   Lower-bound Gamma on a fixed interval chosen so its exponential-in-index factor dominates the series parameter geometrically.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.mittagLefflerRealSummable (β : ℝ) (hβ : 0 < β) (y : ℝ) :
    Summable (fun n : ℕ => y^n / Real.Gamma (β*(n : ℝ)+1))  := by sorry
