-- Prove2me | Theorems.hex_bf.hex_16.Thm_Erdos910_Rudin_Plane_composant_inter_section
-- name    : Erdos910.Rudin.Plane.composant_inter_section
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:44.473465+00:00
-- url     : https://prove2.me/theorems/bf16bad6-f61b-5f50-91fd-34809feaa6fe
-- title:
--   Composants meet sections in countably many components (Rudin 1.5 (b))
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *section* $U$ (`Section`) is $I \cap \operatorname{int}(L_i \cup \dots \cup L_j)$ for links $L_i, \dots, L_j$ of a chain $\Gamma_k$, none of which is an end link or contains $a$, $b$ or $c$; its two *ends* are the parts of $\overline U \setminus U$ towards $L_{i-1}$ and towards $L_{j+1}$. For every point $p$ and section $U$ there is a countable family $\mathcal C$ of connected components of $U$ with
--   $$\operatorname{comp}_I(p) \cap U \subseteq \bigcup \mathcal C,$$
--   where $\operatorname{comp}_I(p)$ is the composant of $p$ in $I$.
--
--   _Role:_ Rudin 1.5 (b), used in Lemma 1.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Subcontinua.lean#L601-L636

import Mathlib
import Definitions.hex_dc.hex_cb.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.composant_inter_section (p : E) (U : Section Q) :
    ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧
      (∀ J ∈ 𝒞, ∃ x ∈ U.carrier, J = connectedComponentIn U.carrier x) ∧
      composant Q.I p ∩ U.carrier ⊆ ⋃₀ 𝒞 := by sorry
