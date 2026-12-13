-- Prove2me | Theorems.hex_75.hex_ee.Thm_Erdos910_Rudin_Chains_IsPiece_lane2_c
-- name    : Erdos910.Rudin.Chains.IsPiece.lane2_c
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:53.445538+00:00
-- url     : https://prove2.me/theorems/75ee2598-3599-596e-95a9-220da8f57dbe
-- title:
--   The returning lane of a piece lies over the right run
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. For a piece $pc$ at depth $d$, the returning lane of the next step over it (`lane2`) starts at a link $c \ge m + 1$, where $m$ is the middle link of stage $s + d + 1$.
--
--   _Role:_ bookkeeping for the chart.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L607-L626

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.IsPiece.lane2_c {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (stages S₀ (s + d + 1)).m + 1 ≤
      (lane2 (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc).c := by sorry
