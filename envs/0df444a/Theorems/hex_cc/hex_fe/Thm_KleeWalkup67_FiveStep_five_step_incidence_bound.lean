-- Prove2me | Theorems.hex_cc.hex_fe.Thm_KleeWalkup67_FiveStep_five_step_incidence_bound
-- name    : KleeWalkup67.FiveStep.five_step_incidence_bound
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T10:40:58.789825+00:00
-- url     : https://prove2.me/theorems/ccfe0b40-7125-4d54-9eb2-e00374e14db7
-- title:
--   Five steps in an abstract polytope on ten labels of rank five
-- statement:
--   Let F be a family of five-element subsets of a ten-element set. Exchanging one element defines adjacency. Each four-element subset of a member has exactly two completions in F. Between every two members there is a walk whose members all contain their intersection. Then every two members can be joined by a walk of at most five steps. The vertex-facet incidences of a simple bounded 5-polytope satisfy these hypotheses.
-- source:
--   I. Adler and G. B. Dantzig, Maximum diameter of abstract polytopes, Mathematical Programming Study 1 (1974), pp. 20–40, Theorems 6.1 and 7.1. https://adler.ieor.berkeley.edu/ilans_pubs/ap_max_diameter_1974.pdf

import Mathlib

namespace KleeWalkup67.FiveStep

theorem five_step_incidence_bound (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (u : Finset (Fin 10)) (hu : u ∈ F) (v : Finset (Fin 10)) (hv : v ∈ F) :
    ∃ w : ℕ → Finset (Fin 10), w 0 = u ∧ w 5 = v ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by sorry

end KleeWalkup67.FiveStep
