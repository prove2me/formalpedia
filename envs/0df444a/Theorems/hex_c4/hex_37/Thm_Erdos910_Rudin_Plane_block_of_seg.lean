-- Prove2me | Theorems.hex_c4.hex_37.Thm_Erdos910_Rudin_Plane_block_of_seg
-- name    : Erdos910.Rudin.Plane.block_of_seg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:58.546545+00:00
-- url     : https://prove2.me/theorems/c437f07d-a990-5b8d-b552-ec8af72c6e0b
-- title:
--   A block from a segment joining two open sets
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. The chain $\Gamma_k$ is the image of the strip $[0, L] \times [0, 1]$, cut into the unit links $[l, l+1] \times [0,1]$, under an embedding $\varphi_k$ (`stage k`). In these coordinates $I$ over the links of a section $U$ is $\varphi_k([i, j+1] \times H_U)$ for a set of heights $H_U \subseteq [0,1]$ (`heights U`). A *block* of a section $U$ is a section built from a sub-block $L_{i'}, \dots, L_{j'}$ of the links $L_i, \dots, L_j$ of $U$ in the same chain (`IsBlock`, Rudin 1.4 (c)). Let $P_1 = I \cap O_1$, $P_2 = I \cap O_2$, $t \in H_Y$, $i < x_1 < x_2 < j + 1$ with $\varphi_Y(x_1, t) \in P_1$, $\varphi_Y(x_2, t) \in P_2$ and $\varphi_Y([x_1, x_2] \times \{t\}) \subseteq U$. Then there are sections $V, Z$ with $Z$ a strip of $Y$, $V$ a block of $Z$, $V \subseteq U$, and the two ends of $V$ lying in $P_1$ and $P_2$ (in either order).
--
--   _Role:_ produces sections in $G(S)$ in Case 2(ii).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Case2Tools.lean#L312-L387

import Mathlib
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.block_of_seg {P₁ P₂ O₁ O₂ : Set E} (hO₁ : IsOpen O₁) (hP₁ : P₁ = Q.I ∩ O₁)
    (hO₂ : IsOpen O₂) (hP₂ : P₂ = Q.I ∩ O₂) {Y U : Section Q} {t x₁ x₂ : ℝ}
    (ht : t ∈ heights Y) (h1 : (Y.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < Y.j + 1)
    (hc1 : (stage Y.k).φ (x₁, t) ∈ P₁) (hc2 : (stage Y.k).φ (x₂, t) ∈ P₂)
    (hseg : ∀ x ∈ Icc x₁ x₂, (stage Y.k).φ (x, t) ∈ U.carrier) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end0 ⊆ P₁ ∧ V.end1 ⊆ P₂) ∨ (V.end0 ⊆ P₂ ∧ V.end1 ⊆ P₁)) := by sorry
