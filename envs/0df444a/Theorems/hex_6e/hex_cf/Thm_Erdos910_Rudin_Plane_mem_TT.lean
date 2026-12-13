-- Prove2me | Theorems.hex_6e.hex_cf.Thm_Erdos910_Rudin_Plane_mem_TT
-- name    : Erdos910.Rudin.Plane.mem_TT
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:39.192413+00:00
-- url     : https://prove2.me/theorems/6ecffbb8-9479-5aec-bc5c-428690a005b5
-- title:
--   The coordinates of Rudin's separator T
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $T$ be the set built in the proof of Lemma 3 (`TT`: the frontier of the region to the left of all leaves). Every $z \in T$ is $\varphi_U(x, y)$ with $i + r \le x \le j + 1 - r$, $y \in H_U$, and $a \le x \le b$ for every leaf $(a, b) \times C$ at any step with $y \in C$.
--
--   _Role:_ locates $T$ inside the leaves.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma3.lean#L157-L185

import Mathlib
import Definitions.hex_01.hex_71.Def_Rudin_Continuum_Lemma3

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem Erdos910.Rudin.Plane.mem_TT {z : E} (hz : z ∈ TT U r f) :
    ∃ x y, z = (stage U.k).φ (x, y) ∧ (U.i : ℝ) + r ≤ x ∧ x ≤ U.j + 1 - r ∧
      y ∈ heights U ∧ ∀ n, ∀ Z ∈ (f n).L, y ∈ Z.C → Z.a ≤ x ∧ x ≤ Z.b := by sorry
