-- Prove2me | Theorems.hex_7d.hex_1f.Thm_Erdos910_Rudin_Plane_cross_or_arc
-- name    : Erdos910.Rudin.Plane.cross_or_arc
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:59.16967+00:00
-- url     : https://prove2.me/theorems/7d1fa515-5d7d-540b-9b31-8df41283aeca
-- title:
--   Crossing or whole arc
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). Let $S$ be closed, $D = I \cap O_D$ and $F = I \cap O_F$ disjoint with $I \setminus S \subseteq D \cup F$, every section meeting $S$ meet both $D$ and $F$, and $S \cap \overline U \subseteq U$. If a point of $S \cap U$ lies on the arc of $Y$ at height $t$, then either some horizontal segment of $Y$ inside $U$ joins $D$ to $F$, or the whole arc of $Y$ at height $t$ lies in $S$.
--
--   _Role:_ used in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L282-L310

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cross_or_arc {S D F OD OF : Set E} (hSc : IsClosed S) (hOD : IsOpen OD)
    (hD : D = Q.I ∩ OD) (hOF : IsOpen OF) (hF : F = Q.I ∩ OF) (hDF : Disjoint D F)
    (hcov : Q.I \ S ⊆ D ∪ F)
    (hsplit : ∀ R : Section Q, (R.carrier ∩ S).Nonempty →
      (D ∩ R.carrier).Nonempty ∧ (F ∩ R.carrier).Nonempty)
    {U : Section Q} (hUS : S ∩ closure U.carrier ⊆ U.carrier) (Y : Section Q) {t xs : ℝ}
    (ht : t ∈ heights Y) (hxs : xs ∈ Ioo (Y.i : ℝ) (Y.j + 1)) (hs : (stage Y.k).φ (xs, t) ∈ S)
    (hsU : (stage Y.k).φ (xs, t) ∈ U.carrier) :
    Cross Y U D F ∨ ∀ x ∈ Ioo (Y.i : ℝ) (Y.j + 1), (stage Y.k).φ (x, t) ∈ S := by sorry
