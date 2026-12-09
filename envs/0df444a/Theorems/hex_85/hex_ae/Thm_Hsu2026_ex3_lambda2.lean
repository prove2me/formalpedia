-- Prove2me | Theorems.hex_85.hex_ae.Thm_Hsu2026_ex3_lambda2
-- name    : Hsu2026.ex3_lambda2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:22:36.341317+00:00
-- url     : https://prove2.me/theorems/85aeec01-e342-5955-a0ad-42d16e5e7003
-- title:
--   Example 3: the two-step sensitivity bound (49)
-- statement:
--   For the chain P_mu = P(z(1 - y)) of Example 3, d_r(Q^(2)_mu, Q^(2)_nu) <= (11/250) ||mu - nu||_1 for all distributions mu, nu.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 3, (49)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex3_lambda2 :
    ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq ex3Chain 2 μ) (prodSeq ex3Chain 2 ν) ≤ 11 / 250 * l1norm (μ - ν) := by sorry

end Hsu2026
