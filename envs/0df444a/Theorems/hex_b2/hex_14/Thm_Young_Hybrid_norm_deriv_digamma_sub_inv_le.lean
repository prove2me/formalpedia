-- Prove2me | Theorems.hex_b2.hex_14.Thm_Young_Hybrid_norm_deriv_digamma_sub_inv_le
-- name    : Young.Hybrid.norm_deriv_digamma_sub_inv_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:59.575071+00:00
-- url     : https://prove2.me/theorems/b2147ac7-f251-54d7-8ab7-00a23a7456da
-- title:
--   |psi'(z) - 1/z| <= C_delta/|z|^2 for Re z >= delta > 0
-- statement:
--   $|\psi '(z) - 1/z| \le  C_\delta /|z|^2$ for $Re z \ge  \delta  > 0$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaFactor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean#L54-L121

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_deriv_digamma_sub_inv_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖deriv Complex.digamma z - 1 / z‖ ≤ (1 / 2 + 2 * (8 / δ + 4) / (3 * δ)) / ‖z‖ ^ 2 := by sorry
