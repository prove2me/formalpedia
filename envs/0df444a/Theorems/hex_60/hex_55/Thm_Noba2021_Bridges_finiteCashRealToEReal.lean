-- Prove2me | Theorems.hex_60.hex_55.Thm_Noba2021_Bridges_finiteCashRealToEReal
-- name    : Noba2021.Bridges.finiteCashRealToEReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:13:33.486221+00:00
-- url     : https://prove2.me/theorems/6055d12e-8ea7-510c-9ea4-70e5cd98ddfa
-- title:
--   Finite real cash verification transfers exactly to the extended-real statement
-- statement:
--   Use finiteness to identify both cash totals with their real lifts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteCashRealToEReal (L R : ℝ≥0∞) (β T w : ℝ)
    (hL : L < ⊤) (hR : R < ⊤) (h : L.toReal-β*R.toReal+T ≤ w) :
    (L:EReal)-(β:EReal)*(R:EReal)+(T:EReal) ≤ (w:EReal) := by sorry
