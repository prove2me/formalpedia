-- Prove2me | Theorems.hex_c7.hex_13.Thm_Erdos910_Rudin_Plane_eq_height
-- name    : Erdos910.Rudin.Plane.eq_height
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:14.978702+00:00
-- url     : https://prove2.me/theorems/c7136210-9189-528a-8e03-dfcb918305f1
-- title:
--   Over one run, a subcontinuum has constant height
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. Let $X \subseteq I$ be closed and preconnected, and suppose all points of $X_t$ lie over an interval $[c, e]$ contained in one run of stage $t$. Then all points of $X_t$ have the same height.
--
--   _Role:_ proper subcontinua are locally horizontal arcs.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L279-L305

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.eq_height {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) {p q : ℝ × ℝ} (hp : p ∈ pre X t)
    (hq : q ∈ pre X t) : p.2 = q.2 := by sorry
