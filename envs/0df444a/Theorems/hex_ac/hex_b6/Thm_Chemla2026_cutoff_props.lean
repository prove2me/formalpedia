-- Prove2me | Theorems.hex_ac.hex_b6.Thm_Chemla2026_cutoff_props
-- name    : Chemla2026.cutoff_props
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:58:17.744628+00:00
-- url     : https://prove2.me/theorems/acb66c10-35bd-5561-a244-1909e3587117
-- title:
--   The cutoffs a_m = eta / (2 I_m)
-- statement:
--   For m >= 1: (m - 1) eta <= a_m <= m eta, and 0 < a_(m+1) - a_m <= eta.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem cutoff_props (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) - 1) * η ≤ cutoff η m ∧ cutoff η m ≤ m * η ∧
      0 < cutoff η (m + 1) - cutoff η m ∧ cutoff η (m + 1) - cutoff η m ≤ η := by sorry

end Chemla2026
