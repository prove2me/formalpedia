-- Prove2me | Theorems.hex_81.hex_94.Thm_SquareMaximality_Rectangle_Bulk_eventually_log_tauRect_square_per_area_between
-- name    : SquareMaximality.Rectangle.Bulk.eventually_log_tauRect_square_per_area_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:15:52.658945+00:00
-- url     : https://prove2.me/theorems/8194d844-8cc0-558f-aec4-e7a5323122a9
-- title:
--   Bulk: eventually log tau Rect square per area between
-- statement:
--   A two-sided finite-size form of the bulk limit.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L413-L426
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L413-L426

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

theorem SquareMaximality.Rectangle.Bulk.eventually_log_tauRect_square_per_area_between
    (hMatrixTree : RectangleCofactorInput) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n in atTop,
      squareLatticeEntropy - eps <
          Real.log (tauRect (n + 1) (n + 1) : ℝ) /
            (((n + 1 : ℕ) : ℝ) ^ 2) ∧
      Real.log (tauRect (n + 1) (n + 1) : ℝ) /
            (((n + 1 : ℕ) : ℝ) ^ 2) <
          squareLatticeEntropy + eps := by sorry
