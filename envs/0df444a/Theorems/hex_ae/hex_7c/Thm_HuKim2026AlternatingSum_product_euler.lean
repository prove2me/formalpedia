-- Prove2me | Theorems.hex_ae.hex_7c.Thm_HuKim2026AlternatingSum_product_euler
-- name    : HuKim2026AlternatingSum.product_euler
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:27.80411+00:00
-- url     : https://prove2.me/theorems/ae7ce8c5-554b-5e62-810f-84c82263b9eb
-- title:
--   Equation (6.3): the parity-restricted Euler identity
-- statement:
--   For n >= 1 and rational a, the sum over 0 <= i <= n with n + i even of C(n, i) E_{n+i}(a) equals a^n (a - 1)^n.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 6, equation (6.3)

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem product_euler (n : ℕ) (_hn : 1 ≤ n) (a : ℚ) :
    ∑ i ∈ (range (n + 1)).filter (fun i => Even (n + i)), (n.choose i : ℚ) * (euler (n + i)).eval a =
      a ^ n * (a - 1) ^ n := by
  sorry

end HuKim2026AlternatingSum
