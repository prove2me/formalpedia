-- Prove2me | Theorems.hex_92.hex_57.Thm_Sabau2026_nonneg_invariant
-- name    : Sabau2026.nonneg_invariant
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:34:51.459401+00:00
-- url     : https://prove2.me/theorems/925700a7-062c-5639-a55b-cabdf4191531
-- title:
--   The nonnegative orthant is forward invariant
-- statement:
--   For any $W,d$, every forward solution stays in $\mathbb R^n_{\ge0}$.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Section 1 (standing fact for (1)); consequence of the lower bound in the proof of Theorem 1

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem nonneg_invariant {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsSolution W d x) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t := by sorry

end Sabau2026
