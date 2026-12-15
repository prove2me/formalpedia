-- Prove2me | Theorems.hex_d0.hex_71.Thm_R36Paper_Prove2Me_x_nine_lift
-- name    : R36Paper.Prove2Me.x_nine_lift
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-15T12:46:03.056603+00:00
-- url     : https://prove2.me/theorems/d071d59b-257a-5dd8-8ca3-6e742cc6598d
-- title:
--   X4 — The nine-vertex lift yields an independent four-set
-- statement:
--   Suppose Good G. Let B be an independent three-set and H a disjoint five-set such that every independent subset of H has size at most two. For an arbitrary vertex parameter d, there is an independent four-set contained in B union H. In the X-line route this follows by adding an auxiliary vertex and applying the nine-point Ramsey bound; d is an ambient witness parameter in the formal statement.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.4, X4, auxiliary vertex construction, PDF p. 6 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=6).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_d7.hex_d7.Def_R36Paper_Prove2Me_Good

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem x_nine_lift (h : Good G) (B H : Finset V) (d : V)
    (hB : B.card = 3) (hH : H.card = 5) (hBH : Disjoint B H)
    (hBI : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b)
    (hHNo3 : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2) :
    ∃ I ⊆ B ∪ H, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  sorry

end R36Paper.Prove2Me
