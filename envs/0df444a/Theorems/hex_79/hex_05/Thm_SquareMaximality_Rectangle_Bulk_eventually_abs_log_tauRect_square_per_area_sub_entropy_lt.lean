-- Prove2me | Theorems.hex_79.hex_05.Thm_SquareMaximality_Rectangle_Bulk_eventually_abs_log_tauRect_square_per_area_sub_entropy_lt
-- name    : SquareMaximality.Rectangle.Bulk.eventually_abs_log_tauRect_square_per_area_sub_entropy_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:55.464441+00:00
-- url     : https://prove2.me/theorems/79057116-7b26-5dec-a165-88b0ee7961b3
-- title:
--   Bulk: eventually abs log tau Rect square per area sub entropy lt
-- statement:
--   An epsilon-form consequence convenient for later finite-size arguments.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L402-L410
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L402-L410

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

theorem SquareMaximality.Rectangle.Bulk.eventually_abs_log_tauRect_square_per_area_sub_entropy_lt
    (hMatrixTree : RectangleCofactorInput) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ n in atTop,
      |Real.log (tauRect (n + 1) (n + 1) : ℝ) /
          (((n + 1 : ℕ) : ℝ) ^ 2) - squareLatticeEntropy| < eps := by sorry
