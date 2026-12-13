-- Prove2me | Theorems.hex_ba.hex_5d.Thm_Erdos910_Rudin_Plane_G_nonempty
-- name    : Erdos910.Rudin.Plane.G_nonempty
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:53.668348+00:00
-- url     : https://prove2.me/theorems/ba5dab18-324e-5e7d-8779-78ec3e15fc7b
-- title:
--   G(S) is not empty (Rudin 1.5 (a))
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). If $S$ is a separator of $I$, then
--   $$G(S) \ne \emptyset.$$
--
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ Rudin 1.5 (a).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/GNonempty.lean#L214-L260

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.G_nonempty {S : Set E} (hS : IsSeparator Q.I S) : (Q.G S).Nonempty := by sorry
