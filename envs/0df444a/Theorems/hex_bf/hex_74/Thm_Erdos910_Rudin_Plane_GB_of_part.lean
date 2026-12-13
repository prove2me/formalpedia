-- Prove2me | Theorems.hex_bf.hex_74.Thm_Erdos910_Rudin_Plane_GB_of_part
-- name    : Erdos910.Rudin.Plane.GB_of_part
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:56.23723+00:00
-- url     : https://prove2.me/theorems/bf7457c8-4c6d-5ca5-9e3f-2af43a7eb9bf
-- title:
--   A box cut out of a section in G(S) is in G(S)
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $X \in G(S)$ and $Z$ a box whose region is $X \cap O$ for an open $O$ containing the ends of $Z$, with the two ends of $Z$ lying in the two ends of $X$ (in either order). Then $Z$ is in $G(S)$ (`GB`).
--
--   _Role:_ passes from sections to boxes.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L272-L302

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.GB_of_part {S : Set E} {X : Section Q} (hXG : X ∈ Q.G S) {Z : Box} {O : Set E}
    (hO : IsOpen O) (hreg : Z.reg U = X.carrier ∩ O) (he : Z.e0 U ∪ Z.e1 U ⊆ O)
    (hor : (Z.e0 U ⊆ X.end0 ∧ Z.e1 U ⊆ X.end1) ∨ (Z.e0 U ⊆ X.end1 ∧ Z.e1 U ⊆ X.end0)) :
    GB U S Z := by sorry
