-- Prove2me | Theorems.hex_c4.hex_0c.Thm_Erdos910_Rudin_Plane_leaf_order
-- name    : Erdos910.Rudin.Plane.leaf_order
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:21.3786+00:00
-- url     : https://prove2.me/theorems/c40c7f17-0cba-502a-ad4b-4f2dc452f520
-- title:
--   Leaves over a common height are ordered
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. In the construction of Lemma 3, if $\beta$ is a leaf at step $n$ and $Z$ a leaf at step $m$ and both contain height $y$, then
--   $$a_\beta \le b_Z.$$
--
--   _Role:_ needed to describe the separator $T$ of Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Lemma3.lean#L76-L87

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

theorem Erdos910.Rudin.Plane.leaf_order {n m : ℕ} {β Z : Box} (hβ : β ∈ (f n).L) (hZ : Z ∈ (f m).L) {y : ℝ}
    (hyβ : y ∈ β.C) (hyZ : y ∈ Z.C) : β.a ≤ Z.b := by sorry
