-- Prove2me | Theorems.hex_90.hex_4a.Thm_erdos825_scaled_merge
-- name    : erdos825_scaled_merge
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T03:46:10.937653+00:00
-- url     : https://prove2.me/theorems/904add82-8c43-5990-83ac-f48d70edb509
-- title:
--   Scaled merge interval lemma for subset sums
-- statement:
--   If the subset sums of D cover [E, E+F], the subset sums of D' cover [E', E'+F'], 0 < c <= F+1, and D is disjoint from c*D', then the subset sums of D union c*D' cover [E+c*E', E+c*E'+F+c*F'].

import Mathlib

open Finset BigOperators

theorem erdos825_scaled_merge (D D' : Finset ℕ) (E F E' F' c : ℕ) (hc : 0 < c) (hcF : c ≤ F + 1)
    (hdisj : Disjoint D (D'.image (fun x => c * x)))
    (h : ∀ k ≤ F, ∃ T ⊆ D, ∑ x ∈ T, x = E + k)
    (h' : ∀ k ≤ F', ∃ T' ⊆ D', ∑ x ∈ T', x = E' + k) :
    ∀ k ≤ F + c * F', ∃ T ⊆ D ∪ D'.image (fun x => c * x), ∑ x ∈ T, x = E + c * E' + k := by sorry
