-- Prove2me | Theorems.hex_94.hex_74.Thm_KleeWalkup67_FiveStep_four_label_exchange
-- name    : KleeWalkup67.FiveStep.four_label_exchange
-- status  : Proved
-- author  : @Igor Valuev
-- created : 2026-11-27T11:17:10.626291+00:00
-- url     : https://prove2.me/theorems/947442a9-ea4c-44eb-887c-203e29f11a2f
-- title:
--   Four differing labels in a ten-label rank-five abstract polytope
-- statement:
--   Among five-label vertices, consider $X=\{0,1,2,3,4\}$ and $Y=\{4,5,6,7,8\}$, and suppose the vertex $\{1,2,3,4,5\}$ is present. If every ridge has exactly two completions and all links are connected, then $X$ and $Y$ admit a walk of at most five exchanges. Every possible counterexample with four differing labels can be relabeled into this form.
-- source:
--   I. Adler and G. B. Dantzig, Maximum diameter of abstract polytopes, Mathematical Programming Study 1 (1974), pp. 20–40, Theorems 6.1 and 7.1. https://adler.ieor.berkeley.edu/ilans_pubs/ap_max_diameter_1974.pdf

import Mathlib

namespace KleeWalkup67.FiveStep

theorem four_label_exchange (F : Finset (Finset (Fin 10)))
    (hcard : ∀ s ∈ F, s.card = 5)
    (hridge : ∀ s ∈ F, ∀ i ∈ s, ∃! t : Finset (Fin 10), t ∈ F ∧ t ≠ s ∧ s.erase i ⊆ t)
    (hlinks : ∀ s ∈ F, ∀ t ∈ F, ∃ (L : ℕ) (w : ℕ → Finset (Fin 10)),
      w 0 = s ∧ w L = t ∧ (∀ k ≤ L, w k ∈ F ∧ s ∩ t ⊆ w k) ∧
      ∀ k < L, (w k \ w (k+1)).card ≤ 1)
    (hx : ({0,1,2,3,4} : Finset (Fin 10)) ∈ F)
    (hy : ({4,5,6,7,8} : Finset (Fin 10)) ∈ F)
    (hp : ({1,2,3,4,5} : Finset (Fin 10)) ∈ F)
    : ∃ w : ℕ → Finset (Fin 10), w 0 = {0,1,2,3,4} ∧ w 5 = {4,5,6,7,8} ∧ (∀ k ≤ 5, w k ∈ F) ∧
      ∀ k < 5, (w k \ w (k+1)).card ≤ 1 := by sorry

end KleeWalkup67.FiveStep
