-- Prove2me | Theorems.hex_a4.hex_a3.Thm_MindUploadClock_affine_drift_feasible_iff
-- name    : MindUploadClock.affine_drift_feasible_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T20:44:05.924627+00:00
-- url     : https://prove2.me/theorems/a4a37fbf-c65f-5dc2-a99e-800d34dd5203
-- title:
--   Exact feasibility test for a proposed clock drift with bounded offset and timestamp jitter
-- statement:
--   An independently reproduced benchmark uses two recording clocks. For each of finitely many already matched synchronization events, let $t_i$ be a reference timestamp relative to a fixed origin and $d_i$ the observed difference between the clocks, in common time units. For a candidate relative drift $s$, ask whether some single offset $c\in[L,U]$ makes all residual timestamp errors at most $\varepsilon\ge0$: $|d_i-(s t_i+c)|\le\varepsilon$. The index set is nonempty and event times may repeat.
--
--   Prove that such an offset exists exactly when both sets of inequalities hold:
--   $$L-\varepsilon\le d_i-s t_i\le U+\varepsilon\quad\text{for every }i,$$
--   $$d_i-d_j-s(t_i-t_j)\le 2\varepsilon\quad\text{for every ordered pair }(i,j).$$
--   The result eliminates the common offset from a finite set of checks on drift candidates. It does not infer event correspondences, assume random timestamp errors, guarantee drift uniqueness, or validate an empirical recording. Any physically admissible drift range should be specified separately.
-- source:
--   mind-upload.com Research guide, Six experiments built from the literature, item 6 (R11–R12) on fixing common clocks and cell correspondences for independent recomputation: https://mind-upload.com/action.html . Linear clock drift as a synchronization model is documented by the Lab Streaming Layer project: https://labstreaminglayer.readthedocs.io/info/time_synchronization.html . The bounded-error criterion is a synthetic certificate, not a description of the LSL estimation algorithm.

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace MindUploadClock

theorem affine_drift_feasible_iff
    (n : ℕ) (t d : Fin (n+1) → ℝ) (s L U ε : ℝ)
    (hLU : L ≤ U) (_hε : 0 ≤ ε) :
    (∃ c : ℝ, L ≤ c ∧ c ≤ U ∧ ∀ i, |d i - (s * t i + c)| ≤ ε) ↔
      (∀ i, L - ε ≤ d i - s * t i ∧ d i - s * t i ≤ U + ε) ∧
      (∀ i j, d i - d j - s * (t i - t j) ≤ 2 * ε) := by sorry
end MindUploadClock
