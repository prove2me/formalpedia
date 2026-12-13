-- Prove2me | Theorems.hex_4b.hex_f5.Thm_Erdos910_Rudin_Chains_StepNum_indep
-- name    : Erdos910.Rudin.Chains.StepNum.indep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:40.718331+00:00
-- url     : https://prove2.me/theorems/4bf53d46-bddf-5ec3-9d3c-74ec08f59336
-- title:
--   Run-invariance passes through the step map
-- statement:
--   Stage $n+1$ sits inside stage $n$ through the step map (`stepMap`, `stepOf`): the new strip is folded once and runs as an outgoing lane over the right run and a returning lane back over both runs, with $N \ge 6$ new links in each old link. Let $A$ be a subset of the new strip which looks the same over all vertical lines within a run (if $x, x'$ are in the same run and $(x, y) \in A$ then $(x', y) \in A$). Then its image under the step map has the same property over the runs of the old strip.
--
--   _Role:_ shows that $I$ looks like a product over each run.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L164-L190

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem Erdos910.Rudin.Chains.StepNum.indep {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L')
    (hind : ∀ x x' y, InRun L' m' x x' → (x, y) ∈ A → (x', y) ∈ A) {x x' y : ℝ}
    (hxx : InRun L m x x') (h : (x, y) ∈ stepMap N u k '' A) : (x', y) ∈ stepMap N u k '' A := by sorry
