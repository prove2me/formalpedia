-- Prove2me | Theorems.hex_57.hex_c7.Thm_Hsu2026_ex2_bounds
-- name    : Hsu2026.ex2_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:22:14.104979+00:00
-- url     : https://prove2.me/theorems/57c759b1-42f6-580f-acc0-446d8fcc36f9
-- title:
--   Example 2: two-step overlap and sensitivity bounds
-- statement:
--   For 0 < gamma < 1/2, every two rows of Q^(2)_mu and Q^(2)_nu have common mass at least 2 (1/2 - gamma)^2, and d_r(Q^(2)_mu, Q^(2)_nu) <= (4 gamma + 4 gamma^2) ||mu - nu||_1.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 2, (43) and the bound on lambda_2*

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex2_bounds (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1 / 2) :
    (∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      2 * (1 / 2 - γ) ^ 2 ≤ overlap (prodSeq (ex2Chain γ) 2 μ i) (prodSeq (ex2Chain γ) 2 ν j)) ∧
    ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq (ex2Chain γ) 2 μ) (prodSeq (ex2Chain γ) 2 ν) ≤
        (4 * γ + 4 * γ ^ 2) * l1norm (μ - ν) := by sorry

end Hsu2026
