-- Prove2me | Theorems.hex_d7.hex_de.Thm_Hsu2026_ex1_lambda1_infinite
-- name    : Hsu2026.ex1_lambda1_infinite
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:21:50.775302+00:00
-- url     : https://prove2.me/theorems/d7de6646-a7f1-5a40-b955-1dcc40ff4c8e
-- title:
--   Example 1: the one-step sensitivity is unbounded
-- statement:
--   For every real M there are distinct distributions mu, nu with d_r(P_mu, P_nu) > M ||mu - nu||_1, so lambda_1* = infinity.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 1, (39)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex1_lambda1_infinite (M : ℝ) :
    ∃ μ ν : Fin 3 → ℝ, IsProbRow μ ∧ IsProbRow ν ∧ μ ≠ ν ∧
      M * l1norm (μ - ν) < rowDist (ex1Chain μ) (ex1Chain ν) := by sorry

end Hsu2026
