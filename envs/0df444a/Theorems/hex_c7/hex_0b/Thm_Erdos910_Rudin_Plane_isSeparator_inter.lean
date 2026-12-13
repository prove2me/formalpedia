-- Prove2me | Theorems.hex_c7.hex_0b.Thm_Erdos910_Rudin_Plane_isSeparator_inter
-- name    : Erdos910.Rudin.Plane.isSeparator_inter
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:57.895108+00:00
-- url     : https://prove2.me/theorems/c70ba0bd-0f5f-51d4-af7a-45ee4aa8294e
-- title:
--   S ∩ V separates I
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $S$ be closed, $V$ a section and $D, F$ disjoint from $S$ with $\overline D \cap F = D \cap \overline F = \emptyset$, $V \setminus S \subseteq D \cup F$, $\operatorname{end}_0(V) \subseteq D$ and $\operatorname{end}_1(V) \subseteq F$. Then
--   $$S \cap V \text{ is a separator of } I.$$
--
--   A *separator* (Rudin's separating set) of $K$ is a closed $F \subseteq K$ such that $K \setminus F$ is not connected (`IsSeparator`).
--
--   _Role:_ produces small separators in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L408-L503

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.isSeparator_inter {S D F : Set E} (hSc : IsClosed S) (V : Section Q)
    (hDF : Disjoint (closure D) F) (hDF' : Disjoint D (closure F)) (hDS : Disjoint D S)
    (hFS : Disjoint F S) (hcov : V.carrier \ S ⊆ D ∪ F) (h0 : V.end0 ⊆ D) (h1 : V.end1 ⊆ F) :
    IsSeparator Q.I (S ∩ V.carrier) := by sorry
