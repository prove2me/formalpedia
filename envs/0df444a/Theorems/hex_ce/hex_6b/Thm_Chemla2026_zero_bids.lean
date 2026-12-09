-- Prove2me | Theorems.hex_ce.hex_6b.Thm_Chemla2026_zero_bids
-- name    : Chemla2026.zero_bids
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:58:39.869236+00:00
-- url     : https://prove2.me/theorems/ce6b4fef-292e-5afb-b545-72d282c17654
-- title:
--   Both bidders bidding zero
-- statement:
--   If both bidders always bid 0, the distribution is valid, each swap gap is at most M/2 and the shortfall equals M = J eta.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.2(B)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem zero_bids (J : ℕ) (η : ℝ) (hη : 0 < η) :
    let p : Fin (J + 1) → ℝ := fun x => if x = 0 then 1 else 0
    IsDist (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 0 ≤ J * η / 2 ∧
    swapGap η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) 1 ≤ J * η / 2 ∧
    shortfall η (fun b : Profile (fun _ : Fin 2 => J) => p (b 0) * p (b 1)) J = J * η := by sorry

end Chemla2026
