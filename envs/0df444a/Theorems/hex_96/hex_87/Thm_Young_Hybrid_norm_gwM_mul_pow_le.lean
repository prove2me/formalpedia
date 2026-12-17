-- Prove2me | Theorems.hex_96.hex_87.Thm_Young_Hybrid_norm_gwM_mul_pow_le
-- name    : Young.Hybrid.norm_gwM_mul_pow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:16.847386+00:00
-- url     : https://prove2.me/theorems/96871f7c-51e6-5ffb-8307-b2a7c3753acc
-- title:
--   |w(sigma + iy)| (1 + |y|)^n <= C uniformly for |sigma| <= B
-- statement:
--   $|w̃(\sigma  + iy)| (1 + |y|)^n \le  C$ uniformly for $|\sigma | \le  B$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussShift.lean#L68-L86

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_gwM_mul_pow_le (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y : ℝ, |σ| ≤ B → ‖gwM (σ + y * I)‖ * (1 + |y|) ^ n ≤ C := by sorry
