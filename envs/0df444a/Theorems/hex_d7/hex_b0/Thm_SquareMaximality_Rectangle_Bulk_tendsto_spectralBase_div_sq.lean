-- Prove2me | Theorems.hex_d7.hex_b0.Thm_SquareMaximality_Rectangle_Bulk_tendsto_spectralBase_div_sq
-- name    : SquareMaximality.Rectangle.Bulk.tendsto_spectralBase_div_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:22.043842+00:00
-- url     : https://prove2.me/theorems/d7b06751-f765-58f8-8b8a-bfd7bdb5509b
-- title:
--   Bulk: tendsto spectral Base div sq
-- statement:
--   The one-dimensional endpoint factor is lower order than the square area.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L292-L308
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L292-L308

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

theorem SquareMaximality.Rectangle.Bulk.tendsto_spectralBase_div_sq :
    Tendsto (fun n : ℕ =>
      spectralBase (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by sorry
