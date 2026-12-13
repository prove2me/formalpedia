-- Prove2me | Theorems.hex_62.hex_26.Thm_Erdos910_Rudin_Plane_end_links_bad
-- name    : Erdos910.Rudin.Plane.end_links_bad
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:22.010732+00:00
-- url     : https://prove2.me/theorems/62265278-3832-538e-9626-51b5fa9b0beb
-- title:
--   End links contain special points
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. For every $k$, the first link and the last link of $\Gamma_k$ each contain one of $a, b, c$.
--
--   _Role:_ explains why sections exclude end links.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Root.lean#L121-L139

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.end_links_bad (k : ℕ) : (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link 0) ∧
    (∃ z ∈ Q.bad, z ∈ (Q.Γ k).link ((Q.Γ k).len - 1)) := by sorry
