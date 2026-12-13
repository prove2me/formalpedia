-- Prove2me | Theorems.hex_ae.hex_7e.Thm_Erdos910_Rudin_Plane_countable_components
-- name    : Erdos910.Rudin.Plane.countable_components
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:38.97027+00:00
-- url     : https://prove2.me/theorems/ae7e99f8-cbce-579f-9571-f0725df8715a
-- title:
--   A proper subcontinuum meets a section in countably many components
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $X \subseteq I$ be closed, preconnected and $X \ne I$, and let $W$ be a section. Then there is a countable $T \subseteq W$ with
--   $$X \cap W \subseteq \bigcup_{z \in T} \operatorname{comp}_W(z),$$
--   where $\operatorname{comp}_W(z)$ is the connected component of $W$ containing $z$.
--
--   _Role:_ from the proof of Rudin 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L582-L599

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.countable_components {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X)
    (hXI : X ⊆ Q.I) (hne : X ≠ Q.I) (W : Section Q) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by sorry
