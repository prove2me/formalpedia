-- Prove2me | Theorems.hex_da.hex_37.Thm_MindUploadOpen_HeterogeneousStability_common_equilibrium
-- name    : MindUploadOpen.HeterogeneousStability.common_equilibrium
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:23:44.220133+00:00
-- url     : https://prove2.me/theorems/da37fab4-1f67-54e9-a7ec-85c1773217b1
-- title:
--   Known result IV.3(i): preservation of the equilibrium set under a positive deformation parameter
-- statement:
--   For every positive deformation parameter and every state in the activity region, that state is an equilibrium of the deformed system if and only if it is an equilibrium of the original model. Diagonal stability is not assumed.
-- source:
--   William Retnaraj, Simone Betteti, Alexander Davydov, Francesco Bullo, and Jorge Cortés, Timescale Limits of Linear-Threshold Networks, arXiv:2604.16710v1, 17 April 2026, https://arxiv.org/html/2604.16710v1 . Proposition IV.3(i), Definition III.1 and equation (8). Compare with the tau=1 member; x lies in X and tau>0. The known uniqueness part (ii) follows from the separate Proposition IV.2 and is not a second open goal.

import Definitions.hex_93.hex_ec.Def_MOP_HeterogeneousStability

open MindUploadOpen.HeterogeneousStability

theorem MindUploadOpen.HeterogeneousStability.common_equilibrium
    (n : ℕ) (hn : 0 < n) (W : Matrix (Fin n) (Fin n) ℝ) (d u : State n)
    (hd : PositiveLeak d) (τ : ℝ) (hτ : 0 < τ) (x : State n)
    (hx : x ∈ rateBox d) :
    tauField W d u τ x = 0 ↔ rateField W d u x = 0 := by sorry
