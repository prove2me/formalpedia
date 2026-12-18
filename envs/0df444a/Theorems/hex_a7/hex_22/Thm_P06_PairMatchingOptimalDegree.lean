-- Prove2me | Theorems.hex_a7.hex_22.Thm_P06_PairMatchingOptimalDegree
-- name    : P06_PairMatchingOptimalDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:15:36.863013+00:00
-- url     : https://prove2.me/theorems/a722e0a0-40a8-5d87-8425-3695fc7eb5c8
-- title:
--   Exact pair-product certificate degree from minimum-weight perfect matching
-- statement:
--   For a finite simple graph with at least one edge and positive integer exponents aᵥ, consider certificates over F₂ for the monomial ∏ᵥqᵥ^aᵥ. The source has independent slots zₑ and wᵥ; clearing all slots must give zero, and substituting zₑ=qᵤqᵥ for each edge e={u,v} and wᵥ=qᵥ²−qᵥ must give the target. The least ordinary source degree is exactly (∑ᵥaᵥ + M)/2, where M is the minimum cost of the explicitly defined weighted perfect-matching gadget after replacing aᵥ by min(aᵥ,deg(v)) plus the parity of the excess. The gadget has at most 4(|V|+|E|) vertices and 16(|V|+|E|)² edges. The theorem proves the reduction and size bound; the polynomial-time minimum-weight matching algorithm is an external result, not a Lean-verified implementation.
-- source:
--   P06 pair-product-slot degree research result; the matching gadget and its exact cost are formalized here. Standard minimum-weight perfect matching is a separate external algorithmic result.

import Definitions.hex_4e.hex_d2.Def_P06_PairMatchingModel

theorem P06_PairMatchingOptimalDegree {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : P06PairMatching.PairEdgeSystem V E) (a : V → ℕ) (hne : Nonempty E) (hpositive : ∀ v, 1 ≤ a v) : P06PairMatching.PairMatchingF2Statement G a := by sorry
