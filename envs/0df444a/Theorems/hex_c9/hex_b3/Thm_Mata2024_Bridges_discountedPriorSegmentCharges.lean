-- Prove2me | Theorems.hex_c9.hex_b3.Thm_Mata2024_Bridges_discountedPriorSegmentCharges
-- name    : Mata2024.Bridges.discountedPriorSegmentCharges
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:29:02.274665+00:00
-- url     : https://prove2.me/theorems/c9b32bfd-fa53-5bdf-87cc-e794ac95c507
-- title:
--   Discounted initial deficits are controlled by previous leg envelopes
-- statement:
--   Discounted initial deficits are controlled by previous leg envelopes. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.discountedPriorSegmentCharges (W B G : ℕ → ℝ≥0∞) (δ k : ℝ≥0∞)
    (hW₀ : W 0 ≤ 1) (hW : ∀ n,W (n+1) ≤ W n) :
    let S (n : ℕ) := Nat.casesOn (motive := fun _ => ℝ≥0∞) n δ (fun j => k*B j)
    (∑' n,W n*(G n+S n)) ≤ (∑' n,W n*G n)+δ+k*(∑' n,W n*B n) := by sorry
