-- Prove2me | Theorems.hex_5e.hex_d0.Thm_SquareMaximality_Rectangle_Bulk_kernelIntegral_le_trapezoid_add
-- name    : SquareMaximality.Rectangle.Bulk.kernelIntegral_le_trapezoid_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:16.736318+00:00
-- url     : https://prove2.me/theorems/5ed07c29-a41d-5a95-b803-f3fceed5c33f
-- title:
--   Bulk: kernel Integral le trapezoid add
-- statement:
--   The right-sum error is at most the endpoint contribution `alpha / a`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L120-L127
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L120-L127

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section

theorem SquareMaximality.Rectangle.Bulk.kernelIntegral_le_trapezoid_add {a : ℕ} (ha : 0 < a) :
    kernelIntegral ≤ trapezoid a + alpha / (a : ℝ) := by sorry
