-- Prove2me | Theorems.hex_86.hex_7a.Thm_Chemla2026_grid_lower
-- name    : Chemla2026.grid_lower
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:59:15.127523+00:00
-- url     : https://prove2.me/theorems/867aa0be-fb93-587f-a9e3-8ac5bfd25b07
-- title:
--   Theorem 2.2(B), lower bound by independent bids
-- statement:
--   For every eps >= 0 there are i.i.d. grid bids with both swap gaps at most eps and shortfall at least max{2 eta, h_M(2 eps) - 2 eta}.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem grid_lower (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ p : Fin (J + 1) → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ ε ∧
      swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ ε ∧
      max (2 * η) (hM (J * η) (2 * ε) - 2 * η) ≤
        shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J := by sorry

end Chemla2026
