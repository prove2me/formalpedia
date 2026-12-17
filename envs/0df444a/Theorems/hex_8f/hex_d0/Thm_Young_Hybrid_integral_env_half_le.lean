-- Prove2me | Theorems.hex_8f.hex_d0.Thm_Young_Hybrid_integral_env_half_le
-- name    : Young.Hybrid.integral_env_half_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:17:54.007584+00:00
-- url     : https://prove2.me/theorems/8fd0f1c6-ccdc-5038-bb1c-db39ca6658a8
-- title:
--   One side
-- statement:
--   One side: $\int _0^{ns} G e \le  2D$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Averaging`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Averaging.lean#L48-L77

import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.integral_env_half_le {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) {s D : ℝ}
    (hs : 0 < s) (hblock : ∀ a, ∫ t in a..a + s, G t ≤ D) (n : ℕ) :
    ∫ t in (0 : ℝ)..n * s, G t * envW s t ≤ 2 * D := by sorry
