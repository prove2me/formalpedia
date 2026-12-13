-- Prove2me | Theorems.hex_4e.hex_40.Thm_Erdos910_Rudin_Plane_mem_G_of_parts
-- name    : Erdos910.Rudin.Plane.mem_G_of_parts
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:54.370222+00:00
-- url     : https://prove2.me/theorems/4e40b535-6b93-5fd5-b392-3596caba8dfa
-- title:
--   A criterion for membership in G(S) by two parts
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). Let $P_0, P_1$ be disjoint, open in $I$ and disjoint from $S$, with $W \setminus S \subseteq P_0 \cup P_1$, $S$ disjoint from the ends of $W$, $\operatorname{end}_0(W) \subseteq \overline{W \cap P_0}$ and $\operatorname{end}_1(W) \subseteq \overline{W \cap P_1}$. Then
--   $$W \in G(S).$$
--
--   _Role:_ a flexible criterion for $G(S)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L130-L152

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.mem_G_of_parts {W : Section Q} {S P₀ P₁ : Set E} (hP0 : ∃ O, IsOpen O ∧ P₀ = Q.I ∩ O)
    (hP1 : ∃ O, IsOpen O ∧ P₁ = Q.I ∩ O) (hd : Disjoint P₀ P₁) (hSP : Disjoint S (P₀ ∪ P₁))
    (hcov : W.carrier \ S ⊆ P₀ ∪ P₁) (hS : Disjoint S W.ends)
    (h0 : W.end0 ⊆ closure (W.carrier ∩ P₀)) (h1 : W.end1 ⊆ closure (W.carrier ∩ P₁)) :
    W ∈ Q.G S := by sorry
