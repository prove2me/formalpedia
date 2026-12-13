-- Prove2me | Theorems.hex_b9.hex_44.Thm_Erdos910_Rudin_Plane_cover_of_line
-- name    : Erdos910.Rudin.Plane.cover_of_line
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:37.452192+00:00
-- url     : https://prove2.me/theorems/b944964c-0ee8-5311-a3f4-418e0d9ccbaf
-- title:
--   A horizontal segment meets a section in countably many components
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. $X_t = \varphi_t^{-1}(X)$ denotes $X$ in the coordinates of stage $t$ (`pre X t`), and $\mathrm{pt}\,r$, $r \in \mathbb{Z}/3$, are the special points $a, b, c$. Let $X \subseteq I$, $W$ a section, and suppose the points of $X_t$ over $W$ lie on a horizontal segment $[c, e] \times \{y\} \subseteq I_{t+1}$. Then there is a countable $T \subseteq W$ with
--   $$X \cap W \subseteq \bigcup_{z \in T} \operatorname{comp}_W(z),$$
--   where $\operatorname{comp}_W(z)$ is the connected component of $W$ containing $z$.
--
--   _Role:_ used in Rudin 1.5 (b).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L556-L580

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cover_of_line {X : Set E} (hXI : X ⊆ Q.I) (W : Section Q) {t : ℕ} {c e y : ℝ}
    (hline : ∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1))
    (hpt : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by sorry
