-- Prove2me | Theorems.hex_77.hex_dc.Thm_Young_Hybrid_norm_iteratedFDeriv_gSep_le
-- name    : Young.Hybrid.norm_iteratedFDeriv_gSep_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:05.04003+00:00
-- url     : https://prove2.me/theorems/77dcc643-bca1-5fed-b1d5-c4b8901b52cc
-- title:
--   |D^i g(z)| <= 80^i
-- statement:
--   **$\|D^i g(z)\| \le  80^i$** at the points with $e^{Re z} \le  8$ and $0 \le  h(Im z) \le  4$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L187-L221

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_iteratedFDeriv_gSep_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hx : Real.exp z.re ≤ 8)
    (hh0 : 0 ≤ hSep R z.im) (hh : hSep R z.im ≤ 4) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (gSep R) z‖ ≤ 80 ^ i := by sorry
