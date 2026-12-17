-- Prove2me | Theorems.hex_c6.hex_97.Thm_Young_Hybrid_norm_zCont_le
-- name    : Young.Hybrid.norm_zCont_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.17026+00:00
-- url     : https://prove2.me/theorems/c69781c7-0488-5b4c-9686-a7d83f6966f4
-- title:
--   Lemma 5.1, the bound
-- statement:
--   **Lemma 5.1, the bound**: for $Re s \ge  \varepsilon  > 0$ and $s \ne  1$, $|zCont c d s| \le  K (1/|s - 1| + 1 + |s|) c^\varepsilon  d^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L690-L716

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

theorem Young.Hybrid.norm_zCont_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → ∀ s : ℂ, ε ≤ s.re → s ≠ 1 →
      ‖zCont c d s‖ ≤ K * (‖s - 1‖⁻¹ + 1 + ‖s‖) * (c : ℝ) ^ ε * (d : ℝ) ^ ε := by sorry
