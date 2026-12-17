-- Prove2me | Theorems.hex_7f.hex_ea.Thm_Young_Hybrid_one_add_four_mul_le
-- name    : Young.Hybrid.one_add_four_mul_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:03.392608+00:00
-- url     : https://prove2.me/theorems/7fea235e-9e05-5864-af11-735c3ab936ee
-- title:
--   (1 + 4R) <= (1 + R/16) e^{5L}
-- statement:
--   $(1 + 4R) \le  (1 + R/16) e^{5L}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L446-L461

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.one_add_four_mul_le {R : ℝ} (hR : 0 < R) :
    1 + 4 * R ≤ (1 + R / 16) * Real.exp (5 * min R 1) := by sorry
