-- Prove2me | Theorems.hex_cd.hex_ce.Thm_Erdos910_Rudin_Chains_IsPiece_exists_hor_eq
-- name    : Erdos910.Rudin.Chains.IsPiece.exists_hor_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:53.451408+00:00
-- url     : https://prove2.me/theorems/cdce5874-c2ec-577a-b14e-d53b4572c034
-- title:
--   Pieces cover the whole block horizontally
-- statement:
--   The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. If $pc$ is a piece of the chart of $[a, b]$ and $a < x_0 < b$, then there is $x \in (c, e)$ with $\mathrm{hor}(x) = x_0$.
--
--   _Role:_ each piece runs all the way across the block.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean#L556-L571

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}

theorem Erdos910.Rudin.Chains.IsPiece.exists_hor_eq {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (a : ℝ) b) : ∃ x ∈ Ioo (pc.c : ℝ) pc.e, pc.hor x = x₀ := by sorry
