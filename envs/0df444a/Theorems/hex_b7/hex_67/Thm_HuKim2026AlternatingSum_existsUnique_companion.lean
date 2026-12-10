-- Prove2me | Theorems.hex_b7.hex_67.Thm_HuKim2026AlternatingSum_existsUnique_companion
-- name    : HuKim2026AlternatingSum.existsUnique_companion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:51.229182+00:00
-- url     : https://prove2.me/theorems/b767e9aa-6255-5a7a-a12a-986d3c47e254
-- title:
--   Section 2: the averaging equation has exactly one polynomial solution
-- statement:
--   For every polynomial f there is exactly one polynomial g with g(x) + g(x+1) = 2 f(x).
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 2, equation (2.1)

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem existsUnique_companion (f : ℚ[X]) : ∃! g : ℚ[X], g + shift g = C 2 * f := by
  sorry

end HuKim2026AlternatingSum
