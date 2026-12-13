-- Prove2me | Theorems.hex_a4.hex_e3.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg_prime
-- name    : Erdos910.Rudin.Plane.mem_closure_of_seg_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:41.944651+00:00
-- url     : https://prove2.me/theorems/a4e36f3b-fda8-55a0-8663-1b204e67d461
-- title:
--   The right end point of a segment is in its closure
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $s < x_0$ with $[s, x_0] \subseteq [i, j+1]$ and $y \in [0, 1]$. If $\varphi_k(x, y) \in X$ for all $x \in (s, x_0)$, then
--   $$\varphi_k(x_0, y) \in \overline X.$$
--
--   _Role:_ elementary closure fact.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Tools.lean#L72-L84

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.mem_closure_of_seg_prime {X : Set E} {x₀ s y : ℝ} (hs : s < x₀)
    (hx : Icc s x₀ ⊆ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ x ∈ Ioo s x₀, (stage U.k).φ (x, y) ∈ X) : (stage U.k).φ (x₀, y) ∈ closure X := by sorry
