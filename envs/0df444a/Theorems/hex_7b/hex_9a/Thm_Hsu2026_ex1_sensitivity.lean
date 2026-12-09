-- Prove2me | Theorems.hex_7b.hex_9a.Thm_Hsu2026_ex1_sensitivity
-- name    : Hsu2026.ex1_sensitivity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:21:26.93416+00:00
-- url     : https://prove2.me/theorems/7b9a87af-7444-575f-8bdd-0eb933672d30
-- title:
--   Example 1: one-step sensitivity ratios
-- statement:
--   With nu = [1, 0, 0] and mu_h = [1 - h, 0, h], 0 < h < 1: d_r(P_{mu_h}, P_nu) / ||mu_h - nu||_1 = 1/(2 sqrt h) and ||T(mu_h) - T(nu)||_1 / ||mu_h - nu||_1 = (1 - h)/(2 sqrt h).
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 1, (39)-(40)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex1_sensitivity (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) / l1norm (![1 - h, 0, h] - ![1, 0, 0])
        = 1 / (2 * Real.sqrt h) ∧
      l1norm (chainMap ex1Chain ![1 - h, 0, h] - chainMap ex1Chain ![1, 0, 0]) /
          l1norm (![1 - h, 0, h] - ![1, 0, 0]) = (1 - h) / (2 * Real.sqrt h) := by sorry

end Hsu2026
