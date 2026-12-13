-- Prove2me | Theorems.hex_91.hex_93.Thm_Erdos910_Rudin_Plane_mem_G_of_isBlock
-- name    : Erdos910.Rudin.Plane.mem_G_of_isBlock
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:55.069093+00:00
-- url     : https://prove2.me/theorems/919376cc-eb5a-55ae-877b-bfafccabe785
-- title:
--   Rudin 1.5 (c), second part
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). A *block* of a section $U$ is a section built from a sub-block $L_{i'}, \dots, L_{j'}$ of the links $L_i, \dots, L_j$ of $U$ in the same chain (`IsBlock`, Rudin 1.4 (c)). Let $S$ be a separator of $I$, $U \in G(S)$, and let $U$ be a block of $V$. Then
--   $$V \in G(S \cap U).$$
--
--   _Role:_ Rudin 1.5 (c).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/BlockG.lean#L129-L334

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.mem_G_of_isBlock {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by sorry
