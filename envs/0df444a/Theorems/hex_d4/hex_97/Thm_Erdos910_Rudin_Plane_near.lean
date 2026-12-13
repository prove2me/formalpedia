-- Prove2me | Theorems.hex_d4.hex_97.Thm_Erdos910_Rudin_Plane_near
-- name    : Erdos910.Rudin.Plane.near
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:59.086698+00:00
-- url     : https://prove2.me/theorems/d497dec6-7856-51e1-b2c4-41b4805d4e3a
-- title:
--   Nearby points stay in a relatively open set
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $P = I \cap O$ with $O$ open, and $\varphi_k(x_0, t_0) \in P$ with $x_0 \in [i, j+1]$, $t_0 \in H_Y$. Then there is $\delta > 0$ such that $\varphi_k(x, y) \in P$ whenever $x \in [i, j+1]$, $y \in H_Y$, $|x - x_0| < \delta$ and $|y - t_0| < \delta$.
--
--   _Role:_ continuity in coordinates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L172-L182

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.near (Y : Section Q) {P O : Set E} (hO : IsOpen O) (hP : P = Q.I ∩ O) {x₀ t₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (Y.i : ℝ) (Y.j + 1)) (ht₀ : t₀ ∈ heights Y)
    (h : (stage Y.k).φ (x₀, t₀) ∈ P) :
    ∃ δ > 0, ∀ x ∈ Icc (Y.i : ℝ) (Y.j + 1), ∀ y ∈ heights Y, |x - x₀| < δ → |y - t₀| < δ →
      (stage Y.k).φ (x, y) ∈ P := by sorry
