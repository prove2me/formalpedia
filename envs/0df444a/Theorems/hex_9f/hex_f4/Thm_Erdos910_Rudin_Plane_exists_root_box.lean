-- Prove2me | Theorems.hex_9f.hex_f4.Thm_Erdos910_Rudin_Plane_exists_root_box
-- name    : Erdos910.Rudin.Plane.exists_root_box
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:10.395298+00:00
-- url     : https://prove2.me/theorems/9ff44f99-b815-5a87-9521-2bfce81642cd
-- title:
--   A section in G(S) contains a box in G(S)
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $G(S)$ is the set of sections $U$ such that $S$ misses the ends of $U$ and $U \setminus S$ is the union of two disjoint sets, open in $I$, whose closures contain the two ends of $U$ (`G`, Rudin 1.4 (e)). A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. If $S$ is closed and $U \in G(S)$, there is $r > 0$ with $i + r < j + 1 - r$ such that the box $(i + r, j + 1 - r) \times H_U$ is in $G(S)$.
--
--   _Role:_ the starting box of Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Root.lean#L21-L119

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_root_box {S : Set E} (hSc : IsClosed S) {U : Section Q} (hU : U ∈ Q.G S) :
    ∃ r > 0, (U.i : ℝ) + r < U.j + 1 - r ∧ GB U S ⟨U.i + r, U.j + 1 - r, heights U⟩ := by sorry
