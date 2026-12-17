-- Prove2me | Theorems.hex_66.hex_93.Thm_Young_Hybrid_norm_deltaFac_le
-- name    : Young.Hybrid.norm_deltaFac_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:36.803597+00:00
-- url     : https://prove2.me/theorems/6693ce3d-1dc1-5641-b969-e83c7dd5f148
-- title:
--   |delta_d^{(c)}(s)| <= K d^eps
-- statement:
--   **$|\delta _d^{(c)}(s)| \le  K d^\varepsilon $** on $Re s \ge  \varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L501-L526

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_deltaFac_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, d ≠ 0 → ∀ s : ℂ, ε ≤ s.re →
      ‖deltaFac c d s‖ ≤ K * (d : ℝ) ^ ε := by sorry
