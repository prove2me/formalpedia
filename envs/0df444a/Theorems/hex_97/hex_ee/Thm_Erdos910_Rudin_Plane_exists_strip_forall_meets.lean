-- Prove2me | Theorems.hex_97.hex_ee.Thm_Erdos910_Rudin_Plane_exists_strip_forall_meets
-- name    : Erdos910.Rudin.Plane.exists_strip_forall_meets
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:06.474654+00:00
-- url     : https://prove2.me/theorems/97eea7d0-4fdc-5474-b270-e72fd7ab63a4
-- title:
--   A strip all of whose strips meet a given section
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). If two sections $V$ and $W$ meet, then $V$ has a strip $X$ such that every strip of $X$ meets $W$.
--
--   _Role:_ used in Rudin 1.5 (d).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Strips.lean#L302-L355

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_forall_meets (V W : Section Q) (h : (V.carrier ∩ W.carrier).Nonempty) :
    ∃ X : Section Q, X.IsStrip V ∧
      ∀ X' : Section Q, X'.IsStrip X → (X'.carrier ∩ W.carrier).Nonempty := by sorry
