-- Prove2me | Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
-- name    : Erdos910.Rudin.Chains.approx_indep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:40.59235+00:00
-- url     : https://prove2.me/theorems/66222bb0-9c47-5763-8b84-eaddd4fa9c84
-- title:
--   Approximations look the same along a run
-- statement:
--   For every $d$ and $s$, the $d$-th approximation (stage $s + d$ in the coordinates of stage $s$, `approx`) looks the same over all vertical lines within a run: if $x, x'$ are in the same run and $(x, y)$ is in it, so is $(x', y)$.
--
--   The middle link $m$ of a stage of length $L$ splits its strip into two *runs*, $[1, m]$ and $[m+1, L-1]$ (`Good`, `InRun`).
--
--   _Role:_ the product structure of $I$ over a run.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Product.lean#L307-L320

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem Erdos910.Rudin.Chains.approx_indep (d : ℕ) : ∀ s x x' y, InRun (stages S₀ s).L (stages S₀ s).m x x' →
    (x, y) ∈ approx S₀ s d → (x', y) ∈ approx S₀ s d := by sorry
