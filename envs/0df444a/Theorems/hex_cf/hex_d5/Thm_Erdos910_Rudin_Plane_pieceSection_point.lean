-- Prove2me | Theorems.hex_cf.hex_d5.Thm_Erdos910_Rudin_Plane_pieceSection_point
-- name    : Erdos910.Rudin.Plane.pieceSection_point
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:04.948594+00:00
-- url     : https://prove2.me/theorems/cfd5110a-266e-5128-8dab-e131d2acc4b5
-- title:
--   Points of a piece section in the coordinates of U
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The *chart* of a block of links $[a, b]$ of stage $s$ describes how stage $s + d$ passes over $[a, b]$: as finitely many *pieces* (`pieces`), each a block of links $[c, e]$ of stage $s + d$ with an affine map $(x, y) \mapsto (\alpha + \sigma x / P,\ \beta + \sigma y / P)$, $\sigma = \pm 1$, into the coordinates of stage $s$ (`Piece`, `hor`, `hgt`). The set of heights a piece covers is $J$. For a piece of the chart of the section $U$, the piece section $V$ (`pieceSection`) satisfies, for $x \in [c, e]$ and $y \in H_V$,
--   $$\varphi_{V}(x, y) = \varphi_U\big(\mathrm{hor}(x), \mathrm{hgt}(y)\big) \quad\text{and}\quad \mathrm{hgt}(y) \in H_U.$$
--
--   _Role:_ relates the coordinates of a piece section to those of $U$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L253-L265

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem Erdos910.Rudin.Plane.pieceSection_point {x y : ℝ} (hx : x ∈ Icc (pc.c : ℝ) pc.e)
    (hy : y ∈ heights (pieceSection U h)) :
    (stage (pieceSection U h).k).φ (x, y) = (stage U.k).φ (pc.hor x, pc.hgt y) ∧
      pc.hgt y ∈ heights U := by sorry
