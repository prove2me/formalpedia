-- Prove2me | Theorems.hex_5a.hex_2a.Thm_Young_Hybrid_abs_iteratedDeriv_hSep_le
-- name    : Young.Hybrid.abs_iteratedDeriv_hSep_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:08.099119+00:00
-- url     : https://prove2.me/theorems/5a2a03e7-12c2-5437-bf74-6ac1720a78c5
-- title:
--   On the relevant set, |h^{(b)}(zeta)| <= 5
-- statement:
--   On the relevant set, $|h^{(b)}(\zeta )| \le  5$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L149-L171

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.abs_iteratedDeriv_hSep_le {R : ℝ} (hR : 0 < R) {ζ : ℝ} (hh : hSep R ζ ≤ 4)
    (hh0 : 0 ≤ hSep R ζ) (b : ℕ) : |iteratedDeriv b (hSep R) ζ| ≤ 5 := by sorry
