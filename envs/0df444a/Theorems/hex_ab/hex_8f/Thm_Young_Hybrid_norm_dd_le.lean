-- Prove2me | Theorems.hex_ab.hex_8f.Thm_Young_Hybrid_norm_dd_le
-- name    : Young.Hybrid.norm_dd_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:02.352245+00:00
-- url     : https://prove2.me/theorems/ab8fadb2-67a2-5c77-9188-0b98e97dc989
-- title:
--   |n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}| <= |s||s+1| n^{-Re s - 2} for n >= 1, Re s >= -2
-- statement:
--   $|n^{-s} - 2(n+1)^{-s} + (n+2)^{-s}| \le  |s||s+1| n^{-Re s - 2}$ for $n \ge  1$, $Re s \ge  -2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L213-L251

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.norm_dd_le {s : ℂ} (hs : -2 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖dd s n‖ ≤ ‖s‖ * ‖s + 1‖ * (n : ℝ) ^ (-s.re - 2) := by sorry
