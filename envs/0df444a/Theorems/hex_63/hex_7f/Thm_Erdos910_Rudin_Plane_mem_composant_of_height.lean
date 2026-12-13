-- Prove2me | Theorems.hex_63.hex_7f.Thm_Erdos910_Rudin_Plane_mem_composant_of_height
-- name    : Erdos910.Rudin.Plane.mem_composant_of_height
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:10.404259+00:00
-- url     : https://prove2.me/theorems/637f2fcd-d548-5175-9d8c-3e880cca2f77
-- title:
--   Points at the same height lie in the same composant
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). For a section $U$, $x, x' \in [i, j+1]$ and $y \in H_U$,
--   $$\varphi_k(x', y) \in \operatorname{comp}_I\big(\varphi_k(x, y)\big).$$
--
--   _Role:_ horizontal arcs lie in single composants.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Root.lean#L222-L246

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_composant_of_height (U : Section Q) {x x' y : ℝ}
    (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1))
    (hy : y ∈ heights U) :
    (stage U.k).φ (x', y) ∈ composant Q.I ((stage U.k).φ (x, y)) := by sorry
