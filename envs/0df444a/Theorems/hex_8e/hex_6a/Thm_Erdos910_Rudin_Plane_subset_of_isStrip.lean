-- Prove2me | Theorems.hex_8e.hex_6a.Thm_Erdos910_Rudin_Plane_subset_of_isStrip
-- name    : Erdos910.Rudin.Plane.subset_of_isStrip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:04.667865+00:00
-- url     : https://prove2.me/theorems/8e6a07ec-a8e5-5989-aefd-87749cb0a143
-- title:
--   Connected sets cannot leave a strip (S1)
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). If $X'$ is a strip of $X$ and $C \subseteq X$ is preconnected and meets $X'$, then
--   $$C \subseteq X'.$$
--
--   _Role:_ property S1 of Rudin's paper.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L41-L62

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.subset_of_isStrip {X X' : Section Q} (h : X'.IsStrip X) {C : Set E} (hC : IsPreconnected C)
    (hCX : C ⊆ X.carrier) (hne : (C ∩ X'.carrier).Nonempty) : C ⊆ X'.carrier := by sorry
