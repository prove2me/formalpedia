-- Prove2me | Theorems.hex_d6.hex_ba.Thm_Young_Hybrid_inv_one_sub_rpow_le
-- name    : Young.Hybrid.inv_one_sub_rpow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:18.854573+00:00
-- url     : https://prove2.me/theorems/d6baa46b-f607-50e5-b48a-8f4d690adc1d
-- title:
--   Local Euler factor bound
-- statement:
--   The local factor: $(1 - p^{-\varepsilon })^{-1} \le  c_p p^\varepsilon $ with $c_p = 1$ when $p^\varepsilon  \ge  2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SmoothCount`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothCount.lean#L60-L86

import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.inv_one_sub_rpow_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else (1 - (2 : ℝ) ^ (-ε))⁻¹) * (p : ℝ) ^ ε := by sorry
