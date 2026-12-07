-- Prove2me | Theorems.hex_67.hex_7a.Thm_Kyprianou_Ch10_Grey_grey_tail_finite_above_largest_root
-- name    : Kyprianou.Ch10.Grey.grey_tail_finite_above_largest_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:00:18.314494+00:00
-- url     : https://prove2.me/theorems/677a2546-d8a8-59a3-9e82-0e9dbba50057
-- title:
--   The finite Grey tail extends to every cutoff strictly above the root
-- statement:
--   Use the given finite tail past its cutoff, and add the compact interval where the continuous positive mechanism has a bounded reciprocal.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity inversePositiveMechanism)

theorem Kyprianou.Ch10.Grey.grey_tail_finite_above_largest_root (T : Mechanism.Parameters) (r a : ℝ) (ha : r < a)
    (hψ : Continuous (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)))
    (hp : ∀ v > r, 0 < Mechanism.psi T (Real.toNNReal v)) (hG : GreyAtInfinity T) :
    (∫⁻ v in Ici a, inversePositiveMechanism T (Real.toNNReal v) ∂(volume : Measure ℝ)) < ⊤ := by sorry
