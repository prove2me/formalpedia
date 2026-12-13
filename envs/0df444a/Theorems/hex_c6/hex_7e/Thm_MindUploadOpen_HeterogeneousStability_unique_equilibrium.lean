-- Prove2me | Theorems.hex_c6.hex_7e.Thm_MindUploadOpen_HeterogeneousStability_unique_equilibrium
-- name    : MindUploadOpen.HeterogeneousStability.unique_equilibrium
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:23:30.607803+00:00
-- url     : https://prove2.me/theorems/c67ea939-6957-5fec-831a-aad7ade44e98
-- title:
--   Known result IV.2: uniqueness of the equilibrium under diagonal stability
-- statement:
--   In the saturated firing-rate model with positive leak rates, if $W-D$ is Lyapunov diagonally stable, then for every constant input there is exactly one equilibrium in the whole real state space.
-- source:
--   William Retnaraj, Simone Betteti, Alexander Davydov, Francesco Bullo, and Jorge Cortés, Timescale Limits of Linear-Threshold Networks, arXiv:2604.16710v1, 17 April 2026, https://arxiv.org/html/2604.16710v1 . Proposition IV.2, including the standing n>0 and positive diagonal D assumptions. This is a known equilibrium result, not the open convergence conjecture.

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability

theorem MindUploadOpen.HeterogeneousStability.unique_equilibrium
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) (hLDS : DiagonallyStable (driftMatrix W d)) :
    ∃! e : State n, rateField W d u e = 0 := by sorry
