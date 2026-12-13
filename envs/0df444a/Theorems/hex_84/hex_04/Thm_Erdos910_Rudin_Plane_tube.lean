-- Prove2me | Theorems.hex_84.hex_04.Thm_Erdos910_Rudin_Plane_tube
-- name    : Erdos910.Rudin.Plane.tube
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:51.021277+00:00
-- url     : https://prove2.me/theorems/8404dd7f-1ba3-5c28-b1be-e650d6bb5dcb
-- title:
--   Tube lemma for horizontal segments
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $Y$ be a section, $i \le a$, $b \le j + 1$, $t \in [0, 1]$ and $O$ open with $\varphi_k(x, t) \in O$ for all $x \in [a, b]$. Then there is $\delta > 0$ with $\varphi_k(x, y) \in O$ for all $x \in [a, b]$ and $y \in [0,1]$ with $|y - t| < \delta$.
--
--   _Role:_ compactness of segments.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L150-L170

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.tube (Y : Section Q) {a b t : ℝ} (ha : (Y.i : ℝ) ≤ a) (hb : b ≤ Y.j + 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {O : Set E} (hO : IsOpen O)
    (h : ∀ x ∈ Icc a b, (stage Y.k).φ (x, t) ∈ O) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1, |y - t| < δ → (stage Y.k).φ (x, y) ∈ O := by sorry
