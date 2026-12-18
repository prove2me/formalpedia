-- Prove2me | Theorems.hex_d8.hex_ce.Thm_ExplainInfoDesign_box_partition_kd
-- name    : ExplainInfoDesign.box_partition_kd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:07:33.860282+00:00
-- url     : https://prove2.me/theorems/d8cef53a-cf86-5794-a616-27d15c0d3448
-- title:
--   Completing grid-separated boxes to a box partition of the cube
-- statement:
--   Let $m\ge1$ and let $D_i=\prod_{k=1}^m(a_{ik},b_{ik}]\subseteq[0,1]^m$, $i\in S$, be finitely many half-open axis-aligned boxes ($0\le a_i\le b_i\le1$). Suppose each box carries an integer label $g_i\in\mathbb Z^m$, the labels are pairwise distinct, and the labels order the boxes coordinatewise: whenever $g_{ik}<g_{jk}$ we have $b_{ik}\le a_{jk}$. Then $[0,1]^m$ can be partitioned into at most
--   $$\max\big(1,\,(2m+1)\,|S|\big)$$
--   axis-aligned boxes (every state lies in exactly one of them) among which every $D_i$ appears as a part.
--
--   The proof is a $k$-d tree: distinct labels allow a cut $x_k\le c$ at a face of some box that separates the family into two nonempty subfamilies without cutting any box, and a single box is completed inside its cell by $2m$ slabs. It replaces Lemma C.2 of the paper, whose claimed bound $(1+4^m)n$ for arbitrary non-overlapping boxes is not established by its proof (removing a box from a part that contains none of its corners leaves a non-rectangular region); here the extra label structure, which the boxes built in the proof of Lemma 4.6 have, makes a linear bound easy.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, replacement for Lemma C.2 (p. 36) in the proof of Lemma 4.6 (p. 39)

import Mathlib
import Definitions.hex_81.hex_6f.Def_ExplainInfoDesign_Rectangular
open MeasureTheory Set

namespace ExplainInfoDesign

theorem box_partition_kd (m : ℕ) (hm : 1 ≤ m) {ι : Type*} (S : Finset ι) (a b : ι → Fin m → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i ≤ b i) (h1 : ∀ i ∈ S, b i ≤ 1)
    (g : ι → Fin m → ℤ) (hinj : Set.InjOn g S)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, ∀ k : Fin m, g i k < g j k → b i k ≤ a j k) :
    ∃ (N : ℕ) (R : Fin N → Set (Fin m → ℝ)), N ≤ max 1 ((2 * m + 1) * S.card) ∧
      (∀ j, IsBox (R j)) ∧ (∀ j, R j ⊆ cube m) ∧ (∀ θ ∈ cube m, ∃! j, θ ∈ R j) ∧
      ∀ i ∈ S, ∃ j, R j = Set.univ.pi (fun k => Ioc (a i k) (b i k)) := by sorry

end ExplainInfoDesign
