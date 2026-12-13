-- Prove2me | Theorems.hex_a7.hex_5b.Thm_Erdos910_Rudin_Plane_strip_arc_of_end
-- name    : Erdos910.Rudin.Plane.strip_arc_of_end
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:40.650741+00:00
-- url     : https://prove2.me/theorems/a75b108b-12bd-524b-a7c0-6c692bc2b4e0
-- title:
--   An arc through an end of a strip lies in the strip
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $V$ be a strip of $U$, $t \in H_U$ and $x \in [i, j+1]$ with $\varphi_U(x, t)$ in an end of $V$. Then the arc of $U$ at height $t$ lies in $V$ and its two end points lie in the two different ends of $V$.
--
--   _Role:_ a variant of the arc lemma for strips.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/StripG.lean#L144-L157

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.strip_arc_of_end {U V : Section Q} (hV : V.IsStrip U) {t x : ℝ} (ht : t ∈ heights U)
    (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hw : (stage U.k).φ (x, t) ∈ V.ends) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) := by sorry
