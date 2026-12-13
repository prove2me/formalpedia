-- Prove2me | Theorems.hex_9d.hex_bc.Thm_Erdos910_Rudin_Plane_seg_side
-- name    : Erdos910.Rudin.Plane.seg_side
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:25.364488+00:00
-- url     : https://prove2.me/theorems/9dbc1745-0de9-5096-82a0-90bbec0edc9d
-- title:
--   A segment missing S lies on one side
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. Let $\beta$ be a box with a splitting $A', B'$ of $\beta \setminus S$ (`Split`), $y \in C$ and $a \le s_1 < s_2 \le b$. If no point $\varphi(x, y)$ with $s_1 < x < s_2$ is in $S$, then all these points lie in $A'$ or all lie in $B'$.
--
--   _Role:_ horizontal segments are connected.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Boxes.lean#L265-L303

import Mathlib
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

theorem Erdos910.Rudin.Plane.seg_side (hβ : β.Ok U) (hsp : Split U S β A' B') {y : ℝ} (hy : y ∈ β.C) {s₁ s₂ : ℝ}
    (hs₁ : β.a ≤ s₁) (hs₂ : s₂ ≤ β.b)
    (hS : ∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∉ S) :
    (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ A') ∨
      (∀ x ∈ Ioo s₁ s₂, (stage U.k).φ (x, y) ∈ B') := by sorry
