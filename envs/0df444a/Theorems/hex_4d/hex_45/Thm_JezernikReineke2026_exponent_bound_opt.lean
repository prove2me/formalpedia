-- Prove2me | Theorems.hex_4d.hex_45.Thm_JezernikReineke2026_exponent_bound_opt
-- name    : JezernikReineke2026.exponent_bound_opt
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:58:13.304412+00:00
-- url     : https://prove2.me/theorems/4d45b552-7e0d-5b89-b5ae-92b5bb02b94e
-- title:
--   Theorem 3.4 proof: E(d, d + r) <= -(k - 1 - eps) d (n - 2d) for r <= eps d
-- statement:
--   For k >= 2, 0 <= d, 2d <= n and 0 <= r <= eps_opt d: E(d, d + r) <= -(k - 1 - eps_opt) d (n - 2d).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, proof of Theorem 3.4

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem exponent_bound_opt (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hd : 0 ≤ d) (hdn : 2 * d ≤ n)
    (_hr : 0 ≤ r) (hre : r ≤ epsOpt k * d) :
    Eform k n d (d + r) ≤ -((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) := by
  sorry

end JezernikReineke2026
