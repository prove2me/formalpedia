-- Prove2me | Theorems.hex_4b.hex_3c.Thm_Erdos910_Rudin_Plane_strip_heights
-- name    : Erdos910.Rudin.Plane.strip_heights
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:26.28285+00:00
-- url     : https://prove2.me/theorems/4b3c3e01-80c7-588e-a0f1-cea17465ffef
-- title:
--   A strip is a closed set of arcs
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). If $V$ is a strip of $U$, there is a closed $K \subseteq H_U$ with
--   $$V = \varphi_U\big((i, j+1) \times K\big).$$
--
--   _Role:_ coordinate description of strips.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L82-L105

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_heights {U V : Section Q} (hV : V.IsStrip U) :
    ∃ K : Set ℝ, IsClosed K ∧ K ⊆ heights U ∧
      V.carrier = (stage U.k).φ '' (Ioo (U.i : ℝ) (U.j + 1) ×ˢ K) := by sorry
