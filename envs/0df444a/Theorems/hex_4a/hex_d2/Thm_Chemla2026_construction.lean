-- Prove2me | Theorems.hex_4a.hex_d2.Thm_Chemla2026_construction
-- name    : Chemla2026.construction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:58:29.063032+00:00
-- url     : https://prove2.me/theorems/4ad27c7d-2b4a-5614-b80b-fdfb5478f46e
-- title:
--   The independent construction reaching 2 a_m - a_m^2 / M
-- statement:
--   For 1 <= m <= J - 1, the i.i.d. bid law built from the tail law of the paper is a probability distribution whose swap gaps are at most a_m^2/(2 M) for both bidders and whose shortfall at M = J eta is at least 2 a_m - a_m^2 / M.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem construction (J : ℕ) (η : ℝ) (hη : 0 < η) (m : ℕ) (hm : 1 ≤ m) (hmJ : m + 1 ≤ J) :
    let p : Fin (J + 1) → ℝ := fun y => lawC J m (y + 1) - lawC J m y
    (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤
      cutoff η m ^ 2 / (2 * (J * η)) ∧
    2 * cutoff η m - cutoff η m ^ 2 / (J * η) ≤
      shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by sorry

end Chemla2026
