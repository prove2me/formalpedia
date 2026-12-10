-- Prove2me | Theorems.hex_ba.hex_3d.Thm_HuKim2026AlternatingSum_collapse
-- name    : HuKim2026AlternatingSum.collapse
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:48:09.45336+00:00
-- url     : https://prove2.me/theorems/ba3d4432-a8de-59a0-b70b-1bd8f4766f0f
-- title:
--   Lemma 2.1: an alternating sum collapses to its two endpoints
-- statement:
--   For every polynomial f and every m >= 1, 2 S_m(f) = Lambda(f) + (-1)^(m-1) g(m), where g is the companion of f.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 2, Lemma 2.1, equation (2.2)

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem collapse (f : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) :
    2 * S m f = Lam f + (-1) ^ (m - 1) * (avgInv f).eval (m : ℚ) := by
  sorry

end HuKim2026AlternatingSum
