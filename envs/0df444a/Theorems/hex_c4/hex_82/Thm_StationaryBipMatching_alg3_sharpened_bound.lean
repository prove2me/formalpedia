-- Prove2me | Theorems.hex_c4.hex_82.Thm_StationaryBipMatching_alg3_sharpened_bound
-- name    : StationaryBipMatching.alg3_sharpened_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:47.531475+00:00
-- url     : https://prove2.me/theorems/c4823f6d-4038-500c-b886-1b765517363b
-- title:
--   Sharpened LP-relative gain of Algorithm 3
-- statement:
--   There is a universal $\delta>0$ such that for every market and every optimal offline LP solution $x$, Algorithm 3 using that solution satisfies
--   $$\mathrm{Gain}(\mathrm{Algorithm\ 3}(x))\ge (1-1/\sqrt e+\delta)\sum_{ij}r_{ij}x_{ij}.$$
--   This is the reward estimate obtained by summing the Appendix E.3 typewise improvement over all online types.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.3, pp. 45–48, Observations E.2, E.4, E.5 and the proof of Theorem 4.1.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward

theorem StationaryBipMatching.alg3_sharpened_bound  : ∃ δ : ℝ, 0 < δ ∧ ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k),
    M.IsTLPoffOptimal x → M.gain (M.alg3Policy x) ≥
      (((1 - 1 / Real.sqrt (Real.exp 1) + δ) * M.lpGain x : ℝ) : EReal) := by sorry
