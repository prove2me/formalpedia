-- Prove2me | Theorems.hex_4a.hex_bd.Thm_Young_Hybrid_norm_digamma_sub_log_le
-- name    : Young.Hybrid.norm_digamma_sub_log_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:14.198795+00:00
-- url     : https://prove2.me/theorems/4abdc88a-e5b3-5126-9f52-6ef15c99474b
-- title:
--   Stirling for the digamma function
-- statement:
--   **Stirling for the digamma function**: $|\psi (z) - log z + 1/(2z)| \le  (|z|⁻^3 + |z|⁻^2)/3$ for $Re z > 0$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L411-L464

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_digamma_sub_log_le {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.digamma z - Complex.log z + 1 / (2 * z)‖ ≤ (1 / ‖z‖ ^ 3 + 1 / ‖z‖ ^ 2) / 3 := by sorry
