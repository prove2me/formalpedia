-- Prove2me | Theorems.hex_93.hex_9a.Thm_Hsu2026_ex3_routing
-- name    : Hsu2026.ex3_routing
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:22:25.098068+00:00
-- url     : https://prove2.me/theorems/939af851-8e60-53b5-9de6-f3311d6c6dfc
-- title:
--   Example 3: the two-step product and its overlap
-- statement:
--   For the routing kernel P(u) of (46) with beta = 1/10: the product P(u) P(v) is (48); P(u) is stochastic for 0 <= u <= 1; rows one and two of P(0)^2 have common mass 9/100; rows one and two of P(0) have none; and along the nonlinear chain every two rows of Q^(2)_mu and Q^(2)_nu have common mass at least 9/100.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 3, (46)-(48)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex3_routing :
    (∀ u v : ℝ, ex3Mat u * ex3Mat v =
      !![9 / 10, v / 10, (1 - v) / 10;
         9 / 100, 9 / 10 + (1 - u + u * v) / 100, u * (1 - v) / 100;
         9 / 100, 9 / 10 + v / 100, (1 - v) / 100]) ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → IsStochastic (ex3Mat u)) ∧
    overlap ((ex3Mat 0 * ex3Mat 0) 0) ((ex3Mat 0 * ex3Mat 0) 1) = 9 / 100 ∧
    overlap (ex3Mat 0 0) (ex3Mat 0 1) = 0 ∧
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      9 / 100 ≤ overlap (prodSeq ex3Chain 2 μ i) (prodSeq ex3Chain 2 ν j)) := by sorry

end Hsu2026
