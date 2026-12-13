-- Prove2me | Theorems.hex_92.hex_c7.Thm_Erdos910_Rudin_Plane_not_two_bad
-- name    : Erdos910.Rudin.Plane.not_two_bad
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:12.040126+00:00
-- url     : https://prove2.me/theorems/92c74ecc-bc43-558e-a9b2-9f094845f910
-- title:
--   A proper subcontinuum avoids two special points
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Let $X \subseteq I$ be closed, preconnected and $X \ne I$. Then $X$ cannot contain both $\mathrm{pt}\,r$ and $\mathrm{pt}(r + 2)$, for any $r \in \mathbb{Z}/3$.
--
--   _Role:_ the special points lie in three different composants.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L324-L376

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.not_two_bad {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    (hne : X ≠ Q.I) {r : Fin 3} (h0 : pt (base planeHomeomorph) r ∈ X)
    (h2 : pt (base planeHomeomorph) (r + 2) ∈ X) : False := by sorry
