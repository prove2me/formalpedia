-- Prove2me | Theorems.hex_48.hex_c4.Thm_Erdos910_Rudin_Plane_near_e1
-- name    : Erdos910.Rudin.Plane.near_e1
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:25.833654+00:00
-- url     : https://prove2.me/theorems/48c4902e-bc78-5e43-bb6a-ca7adcb166e9
-- title:
--   Near the right end, a box lies on the second side
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $S$ be closed and miss the ends of the box $\beta$, let $A', B'$ split $\beta \setminus S$ with the left end in $\overline{A'}$ and the right end in $\overline{B'}$, and let $y \in C$. Then there is $\eta > 0$ with $\varphi(x, y') \in B'$ for all $x \in (b - \eta, b)$ and $y' \in C$ with $|y' - y| < \eta$.
--
--   _Role:_ local control near the ends of a box.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Boxes.lean#L400-L476

import Mathlib
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.near_e1 (hSc : IsClosed S) (hβ : β.Ok U) (hSe : Disjoint S (β.e0 U ∪ β.e1 U))
    (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) :
    ∃ η > 0, ∀ x ∈ Ioo (β.b - η) β.b, ∀ y' ∈ β.C, |y' - y| < η →
      (stage U.k).φ (x, y') ∈ B' := by sorry
