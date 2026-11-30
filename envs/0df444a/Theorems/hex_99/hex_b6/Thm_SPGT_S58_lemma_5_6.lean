-- Prove2me | Theorems.hex_99.hex_b6.Thm_SPGT_S58_lemma_5_6
-- name    : SPGT.S58.lemma_5_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:46:18.57679+00:00
-- url     : https://prove2.me/theorems/99b64a40-a25f-5c9d-ae6b-9a48977fd73f
-- title:
--   CRST 5.6 (tracks through two vertices)
-- statement:
--   Let $c_1,c_2$ be distinct nonadjacent vertices of a finite graph $H$ such that $H\setminus\{c_1,c_2\}$ is connected. For $i=1,2$ let the neighbours of $c_i$ be partitioned into two sets $A_i,B_i$ (so the edges at $c_i$ are partitioned into the edges $c_ia$, $a\in A_i$, and $c_ib$, $b\in B_i$), where $A_1,A_2$ are nonempty and at least one of $B_1,B_2$ is nonempty. Assume that $H\setminus\{c_i,a\}$ is connected for every $a\in A_i$ ($i=1,2$), and that no vertex of $H$ is incident with all the edges $c_ia$ ($a\in A_i$, $i=1,2$). Then one of the following holds:
--
--   1. there is a track in $H$ with first edge $ac_1$ ($a\in A_1$), second edge $c_1b$ ($b\in B_1$), last vertex $c_2$ and last edge $xc_2$ with $x\in A_2$; or
--   2. the same with the roles of $1$ and $2$ exchanged.
--
--   This lemma is used in the proof of CRST 5.7 to show that the edge sets $B_1,B_2$ are empty in the extremal configurations.
--
--   **Formalization Note** Tracks are vertex lists `p` (`IsTrack`), so the first edge is `p[0]p[1]`, the second `p[1]p[2]`, and the last edge `p[len-2]p[len-1]`; "$H\setminus S$ connected" is `(H.induce Sᶜ).Connected`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006) 51-229, https://annals.math.princeton.edu/2006/164-1/p02, pp. 76-77, statement 5.6

import Mathlib
import Definitions.hex_b2.hex_63.Def_StrongPerfectGraph_LineGraph_IsTrack

open StrongPerfectGraph.LineGraph

namespace SPGT.S58

theorem lemma_5_6 {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (c₁ c₂ : U)
    (hne : c₁ ≠ c₂) (hnadj : ¬ H.Adj c₁ c₂) (hconn : (H.induce ({c₁, c₂} : Set U)ᶜ).Connected)
    (A₁ B₁ A₂ B₂ : Set U)
    (h₁ : ∀ x, H.Adj c₁ x ↔ x ∈ A₁ ∨ x ∈ B₁) (h₁d : Disjoint A₁ B₁)
    (h₂ : ∀ x, H.Adj c₂ x ↔ x ∈ A₂ ∨ x ∈ B₂) (h₂d : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (he₁ : ∀ a ∈ A₁, (H.induce ({c₁, a} : Set U)ᶜ).Connected)
    (he₂ : ∀ a ∈ A₂, (H.induce ({c₂, a} : Set U)ᶜ).Connected)
    (hcov : ¬ ∃ z : U, (∀ a ∈ A₁, z = c₁ ∨ z = a) ∧ (∀ a ∈ A₂, z = c₂ ∨ z = a)) :
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₁ ∧ p[1]? = some c₁ ∧
      p[2]? = some b ∧ b ∈ B₁ ∧ p.getLast? = some c₂ ∧ p[p.length - 2]? = some x ∧ x ∈ A₂) ∨
    (∃ p : List U, IsTrack H p ∧ ∃ a b x : U, p.head? = some a ∧ a ∈ A₂ ∧ p[1]? = some c₂ ∧
      p[2]? = some b ∧ b ∈ B₂ ∧ p.getLast? = some c₁ ∧ p[p.length - 2]? = some x ∧ x ∈ A₁) := by sorry

end SPGT.S58
