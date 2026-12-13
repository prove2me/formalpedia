-- Prove2me | Theorems.hex_87.hex_80.Thm_Lyu2026GHZDepth_witness_value
-- name    : Lyu2026GHZDepth.witness_value
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:23.644215+00:00
-- url     : https://prove2.me/theorems/87807cc5-0e4d-5da4-b15d-4b04209cd2e5
-- title:
--   Tr(W_y rho(x)) = 2 Y (1-x)/2^N - x
-- statement:
--   For N >= 1, sum_A y_A (rho(z_A) + rho(zbar_A)) - 2 Re rho(0^N,1^N) = 2 (sum_A y_A)(1-x)/2^N - x.
-- source:
--   L. Lyu, Exact Entanglement Depth of Noisy GHZ States, arXiv:2612.13849 (2026), Theorem 1, proof

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib

namespace Lyu2026GHZDepth

open Finset

theorem witness_value {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (y : Finset (Fin N) → ℝ) :
    ∑ A ∈ cutReps N, y A * ((rhoWN N x (cutStr A) (cutStr A)).re +
        (rhoWN N x (flipStr (cutStr A)) (flipStr (cutStr A))).re) -
      2 * (rhoWN N x (zeroStr N) (oneStr N)).re =
      2 * covVal N y * (1 - x) / 2 ^ N - x := by
  sorry

end Lyu2026GHZDepth
