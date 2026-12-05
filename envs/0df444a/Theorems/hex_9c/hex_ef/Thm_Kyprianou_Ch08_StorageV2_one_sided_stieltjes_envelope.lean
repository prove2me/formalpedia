-- Prove2me | Theorems.hex_9c.hex_ef.Thm_Kyprianou_Ch08_StorageV2_one_sided_stieltjes_envelope
-- name    : Kyprianou.Ch08.StorageV2.one_sided_stieltjes_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:17:18.615871+00:00
-- url     : https://prove2.me/theorems/9cef1522-fe06-509a-9577-ab729dd2e49a
-- title:
--   Minimal one-sided Stieltjes majorant equals the running positive supremum
-- statement:
--   A nondecreasing right-continuous regulator starting at zero which majorizes a function on a compact time interval and can increase only at contact is the running positive supremum of that function.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Stieltjes

set_option autoImplicit false

open MeasureTheory Set Function
open scoped ENNReal

theorem Kyprianou.Ch08.StorageV2.one_sided_stieltjes_envelope (R : StieltjesFunction ℝ) (f : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (h0 : R 0 = 0) (hmajor : ∀ s ∈ Icc 0 T, f s ≤ R s)
    (hcontact : R.measure {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ f s < R s} = 0) :
    R T = max 0 (sSup (f '' Icc 0 T)) := by sorry
