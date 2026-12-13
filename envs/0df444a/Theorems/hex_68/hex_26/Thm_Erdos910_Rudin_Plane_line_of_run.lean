-- Prove2me | Theorems.hex_68.hex_26.Thm_Erdos910_Rudin_Plane_line_of_run
-- name    : Erdos910.Rudin.Plane.line_of_run
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:12.024793+00:00
-- url     : https://prove2.me/theorems/68260212-8e1d-51d5-89ff-08288d7bb3ed
-- title:
--   Over one run, a subcontinuum lies on a horizontal segment
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. Let $X \subseteq I$ be closed and preconnected, and suppose $X_t$ lies over an interval inside one run of stage $t$. Then there are $c, e, y$ with $[c, e] \times \{y\} \subseteq I_{t+1}$ such that every point of $X_t$ lies in $[c, e] \times \{y\}$.
--
--   _Role:_ used in Rudin 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L307-L320

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.line_of_run {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) :
    ∃ c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e ∧ p.2 = y := by sorry
