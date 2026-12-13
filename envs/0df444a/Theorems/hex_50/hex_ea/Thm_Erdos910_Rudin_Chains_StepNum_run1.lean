-- Prove2me | Theorems.hex_50.hex_ea.Thm_Erdos910_Rudin_Chains_StepNum_run1
-- name    : Erdos910.Rudin.Chains.StepNum.run1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:44.676847+00:00
-- url     : https://prove2.me/theorems/50ea3339-dc6f-5e47-b0af-d740a1b83a95
-- title:
--   The outgoing lane comes from the left run
-- statement:
--   Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. If $m + 1 \le x \le L - 1$, then
--   $$xN - u \in [1, m'],$$
--   where $m'$ is the middle link of the new strip.
--
--   _Role:_ bookkeeping for the step map.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L138-L148

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.run1 {x : ℝ} (hx : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1)) :
    x * N - u ∈ Icc (1 : ℝ) m' := by sorry
