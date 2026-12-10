-- Prove2me | Theorems.hex_ac.hex_48.Thm_AdaptiveRefresh_Main_adjacency_and_termination_continuous
-- name    : AdaptiveRefresh.Main.adjacency_and_termination_continuous
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-09T23:16:55.862815+00:00
-- url     : https://prove2.me/theorems/ac489f5a-49b8-502a-9ca9-f0f17c82dd55
-- title:
--   Joint adjacency-error and termination bound
-- statement:
--   On one event of probability at least $1-m^{-9}$, the fast process stops by analytical step $8m^2$ and its transient adjacency error at every step is at most $\eta\Delta/2$. This common event is the one obtained in the proof of Lemma 4.10 by bounding refresh-count failure, true-counter failure, and the matrix tail. The time bound is the deterministic consequence of the capped refresh count used in Lemma 4.3.
-- source:
--   Maximilian Probst Gutenberg, Yu-Cheng Yeh, Gernot Zöcklein, STOC 2027 submission #894 (October 2026), Lemma 4.10, printed p. 12 (PDF p. 13). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess
import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw

set_option autoImplicit false
open MeasureTheory

namespace AdaptiveRefresh.Main

theorem adjacency_and_termination_continuous (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (hS : Measurable S) :
    ENNReal.ofReal (1 - (G.length : ℝ)⁻¹ ^ 9) ≤ continuousTapeLaw {ω |
      (refreshRun n G η t false S ω (8 * G.length ^ 2)).stopped = true ∧
      ∀ i : ℕ, opNorm (adjacencyError (refreshRun n G η t false S ω i)) ≤
        η * initialMaxDegree n G / 2} := by sorry

end AdaptiveRefresh.Main
