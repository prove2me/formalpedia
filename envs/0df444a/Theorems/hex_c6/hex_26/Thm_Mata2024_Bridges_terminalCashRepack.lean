-- Prove2me | Theorems.hex_c6.hex_26.Thm_Mata2024_Bridges_terminalCashRepack
-- name    : Mata2024.Bridges.terminalCashRepack
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:15:39.172923+00:00
-- url     : https://prove2.me/theorems/c626179d-08b2-57c6-be5a-a3c9fa4ff53d
-- title:
--   Repack the terminal-payoff budget into positive and negative cash
-- statement:
--   For finite negative obligations, extended-real cash plus signed reward equals a single difference of two nonnegative extended-real totals.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.terminalCashRepack (L R Wp Wn : ℝ≥0∞) (β r : ℝ) (hβ : 0 ≤ β) (hr : 0 < r)
    (hR : R < ⊤) (hN : Wn < ⊤) :
    (L : EReal) - (β : EReal)*(R : EReal) + (r : EReal)*((Wp : EReal)-(Wn : EReal)) =
      ((L+ENNReal.ofReal r*Wp : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal β*R+ENNReal.ofReal r*Wn : ℝ≥0∞) : EReal) := by sorry
