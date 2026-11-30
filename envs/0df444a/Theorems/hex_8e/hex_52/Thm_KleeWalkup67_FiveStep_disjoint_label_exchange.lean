-- Prove2me | Theorems.hex_8e.hex_52.Thm_KleeWalkup67_FiveStep_disjoint_label_exchange
-- name    : KleeWalkup67.FiveStep.disjoint_label_exchange
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T11:17:06.695043+00:00
-- url     : https://prove2.me/theorems/8e521762-3bc5-5390-9046-ae96a7115193
-- title:
--   Disjoint vertices in a ten-label rank-five abstract polytope
-- statement:
--   Consider complementary five-label vertices $X=\{0,1,2,3,4\}$ and $Y=\{5,6,7,8,9\}$, with the two specified neighbors $\{1,2,3,4,5\}$ and $\{1,5,7,8,9\}$. If every ridge has exactly two completions and all links are connected, then the endpoints can be joined in five exchanges. In every possible counterexample with disjoint endpoints, two neighboring vertices can be put into this form by permuting the labels on each side.
-- source:
--   I. Adler and G. B. Dantzig, Maximum diameter of abstract polytopes, Mathematical Programming Study 1 (1974), pp. 20–40, Theorems 6.1 and 7.1. https://adler.ieor.berkeley.edu/ilans_pubs/ap_max_diameter_1974.pdf

import Mathlib

namespace KleeWalkup67.FiveStep

theorem disjoint_label_exchange (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (hx : ({0,1,2,3,4} : Finset (Fin 10)) ∈ F)
    (hy : ({5,6,7,8,9} : Finset (Fin 10)) ∈ F)
    (hp : ({1,2,3,4,5} : Finset (Fin 10)) ∈ F)
    (hq : ({1,5,7,8,9} : Finset (Fin 10)) ∈ F)
    : ∃ w : ℕ → Finset (Fin 10), w 0 = {0,1,2,3,4} ∧ w 5 = {5,6,7,8,9} ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by sorry

end KleeWalkup67.FiveStep
