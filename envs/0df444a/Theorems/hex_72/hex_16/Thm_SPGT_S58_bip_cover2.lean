-- Prove2me | Theorems.hex_72.hex_16.Thm_SPGT_S58_bip_cover2
-- name    : SPGT.S58.bip_cover2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:04.255929+00:00
-- url     : https://prove2.me/theorems/7216b80e-8958-55c5-8bf8-de9df5159cce
-- title:
--   Kőnig's theorem for matching number at most two
-- statement:
--   Let $H$ be a finite graph with a proper 2-colouring, so that $H$ is bipartite, and let $Y$ be a set of edges of $H$. If $Y$ contains no three pairwise disjoint edges, then there is a set $C$ of at most two vertices of $H$ such that every edge of $Y$ has an end in $C$:
--
--   $$\nu(Y)\le 2\ \Longrightarrow\ \tau(Y)\le 2.$$
--
--   This is the special case of Kőnig's theorem (in a bipartite graph, the maximum size of a matching equals the minimum size of a vertex cover) that is needed in the proof of 5.7.
-- source:
--   D. Kőnig (1931); used in Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), p. 80, proof of 5.7

import Mathlib

namespace SPGT.S58

theorem bip_cover2 {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (Y : Set (Sym2 U)) (hY : Y ⊆ H.edgeSet)
    (h3 : ¬ ∃ e₁ e₂ e₃ : Sym2 U, e₁ ∈ Y ∧ e₂ ∈ Y ∧ e₃ ∈ Y ∧
      (∀ z, z ∈ e₁ → z ∉ e₂) ∧ (∀ z, z ∈ e₁ → z ∉ e₃) ∧ (∀ z, z ∈ e₂ → z ∉ e₃)) :
    ∃ C : Finset U, C.card ≤ 2 ∧ ∀ e ∈ Y, ∃ c ∈ C, c ∈ e := by sorry

end SPGT.S58
