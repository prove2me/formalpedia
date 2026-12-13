-- Prove2me | Theorems.hex_88.hex_63.Thm_Erdos910_Rudin_Plane_exists_strip_near
-- name    : Erdos910.Rudin.Plane.exists_strip_near
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:25:27.516412+00:00
-- url     : https://prove2.me/theorems/88638445-4673-5a73-b085-0922035b4eda
-- title:
--   Strips of nearby heights
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). A *strip* of a section $U$ is a subsection whose ends lie in the ends of $U$ (`IsStrip`, Rudin 1.4 (d)). Let $Z$ be a strip of $U$, $x \in (i, j+1)$, $t \in H_U$ with $\varphi_U(x, t) \in Z$, and $\varepsilon > 0$. Then $Z$ has a strip $Z_0$ all of whose points are $\varphi_U(x'', t'')$ with $x'' \in (i, j+1)$, $t'' \in H_U$ and $|t'' - t| < \varepsilon$.
--
--   _Role:_ localises strips in the height direction.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/DisjointStrips.lean#L162-L195

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_near {U Z : Section Q} (hZ : Z.IsStrip U) {x t : ℝ}
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (ht : t ∈ heights U)
    (hp : (stage U.k).φ (x, t) ∈ Z.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : Section Q, Z₀.IsStrip Z ∧ ∀ q ∈ Z₀.carrier, ∃ x'' ∈ Ioo (U.i : ℝ) (U.j + 1),
      ∃ t'' ∈ heights U, |t'' - t| < ε ∧ q = (stage U.k).φ (x'', t'') := by sorry
