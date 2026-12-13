-- Prove2me | Theorems.hex_bb.hex_9c.Thm_Erdos910_Rudin_Plane_mem_closure_arc
-- name    : Erdos910.Rudin.Plane.mem_closure_arc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:40.586269+00:00
-- url     : https://prove2.me/theorems/bb9caa78-aa47-51ae-9e11-e49f8d1c4665
-- title:
--   Points of the closed strip lie in the closure of their arc
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). For a section $W$, $x \in [i, j+1]$ and $y \in [0,1]$,
--   $$\varphi_k(x, y) \in \overline{\operatorname{arc}(W, y)}.$$
--
--   _Role:_ elementary closure fact.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/StripG.lean#L59-L69

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_closure_arc (W : Section Q) {x y : ℝ} (hx : x ∈ Icc (W.i : ℝ) (W.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) : (stage W.k).φ (x, y) ∈ closure (arc W y) := by sorry
