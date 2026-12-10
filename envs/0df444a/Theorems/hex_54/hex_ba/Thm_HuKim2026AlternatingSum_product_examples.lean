-- Prove2me | Theorems.hex_54.hex_ba.Thm_HuKim2026AlternatingSum_product_examples
-- name    : HuKim2026AlternatingSum.product_examples
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:57:21.513682+00:00
-- url     : https://prove2.me/theorems/54ba58c2-860f-53c4-b43a-06f2eec26510
-- title:
--   Section 6: the case n = 2
-- statement:
--   E_2(a) + E_4(a) = a^2 (a - 1)^2 and 2 B_3(a) = a (a - 1)(2a - 1).
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 6

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem product_examples (a : ℚ) :
    (euler 2).eval a + (euler 4).eval a = a ^ 2 * (a - 1) ^ 2 ∧
      2 * (Polynomial.bernoulli 3).eval a = a * (a - 1) * (2 * a - 1) := by
  sorry

end HuKim2026AlternatingSum
