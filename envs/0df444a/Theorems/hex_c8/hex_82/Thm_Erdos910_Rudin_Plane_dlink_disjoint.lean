-- Prove2me | Theorems.hex_c8.hex_82.Thm_Erdos910_Rudin_Plane_dlink_disjoint
-- name    : Erdos910.Rudin.Plane.dlink_disjoint
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:04.581532+00:00
-- url     : https://prove2.me/theorems/c88238a0-2799-54aa-8cda-96f9205ddfeb
-- title:
--   Designated links eventually miss a closed set
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $F$ be closed and $\mathrm{pt}\,r \notin F$. Then there is $n_0$ such that for all $t \ge n_0$ the designated link of stage $t$ belonging to $\mathrm{pt}\,r$ (`dlink`: first, middle or last link) is disjoint from $F$.
--
--   _Role:_ locates the special points among the designated links.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L236-L246

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.dlink_disjoint {F : Set E} (hF : IsClosed F) {r : Fin 3}
    (hr : pt (base planeHomeomorph) r ∉ F) :
    ∃ n₀ : ℕ, ∀ t, n₀ ≤ t → Disjoint ((stage t).dlink (r - t)) F := by sorry
