-- Prove2me | Theorems.hex_d5.hex_b2.Thm_Kozyakin2026_example_bounded
-- name    : Kozyakin2026.example_bounded
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:58:07.582804+00:00
-- url     : https://prove2.me/theorems/d5b28a07-7301-5728-b6a7-b258ce4abd3e
-- title:
--   Example: $\mathcal A=\{[2]\}$, $\mathcal B=\{[1/2]\}$ satisfies (1) and (2)
-- statement:
--   For $1\times1$ real matrices, $\mathcal A=\{[2]\}$ and $\mathcal B=\{[1/2]\}$ with the absolute value as norm satisfy conditions (1) and (2).
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), non-vacuity check (not in the paper)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem example_bounded :
    Cond1 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 / 2 : ℝ)]}
      (fun X => ‖X 0 0‖) ∧
    Cond2 ({!![(2 : ℝ)]} : Set (Matrix (Fin 1) (Fin 1) ℝ)) {!![(1 / 2 : ℝ)]}
      (fun X => ‖X 0 0‖) := by sorry

end Kozyakin2026
