-- Prove2me | Theorems.hex_49.hex_e0.Thm_Gabric2026_cor_complexity
-- name    : Gabric2026.cor_complexity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:46:09.912483+00:00
-- url     : https://prove2.me/theorems/49e0a4ce-e5fb-56ea-9ee1-80706bf10acf
-- title:
--   Corollary 10: P_w(n) = O(k n^2) and F_w(n) = O(k n^3) for rich words
-- statement:
--   There is an absolute constant C such that every finite rich word over a k-letter alphabet, and every infinite word over k letters all of whose prefixes are rich, has at most C k n^2 distinct palindromic factors and at most C k n^3 distinct factors of each length n >= 1.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Corollary 10

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem cor_complexity : ∃ C : ℝ, 0 < C ∧
    (∀ (k : ℕ) (w : List (Fin k)), IsRich w → ∀ n : ℕ, 1 ≤ n →
      (palCount w n : ℝ) ≤ C * k * (n : ℝ) ^ 2 ∧ (facCount w n : ℝ) ≤ C * k * (n : ℝ) ^ 3) ∧
    (∀ (k : ℕ) (w : ℕ → Fin k), (∀ N : ℕ, IsRich (List.ofFn (fun i : Fin N => w i))) →
      ∀ n : ℕ, 1 ≤ n →
      ((Set.ncard {u : List (Fin k) | u.reverse = u ∧
          ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} : ℕ) : ℝ) ≤ C * k * (n : ℝ) ^ 2 ∧
      ((Set.ncard {u : List (Fin k) |
          ∃ i : ℕ, u = List.ofFn (fun j : Fin n => w (i + j))} : ℕ) : ℝ) ≤ C * k * (n : ℝ) ^ 3) := by
  sorry

end Gabric2026
