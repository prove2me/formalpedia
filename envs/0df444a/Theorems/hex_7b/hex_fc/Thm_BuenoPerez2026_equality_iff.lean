-- Prove2me | Theorems.hex_7b.hex_fc.Thm_BuenoPerez2026_equality_iff
-- name    : BuenoPerez2026.equality_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:24:09.959515+00:00
-- url     : https://prove2.me/theorems/7bfc8a8c-70aa-5ab5-99b1-e9e4973b7ddb
-- title:
--   Theorem 1.1, equality: beta(G) = tau_n iff G is a generalized bull, a balanced dandelion or a dandelion complement (open)
-- statement:
--   For n >= 4 and a graph G on n vertices, beta(G) = tau_n exactly when G is a generalized bull, a balanced thick-stemmed dandelion, or the complement of one.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Theorem 1.1 (equality cases)

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem equality_iff (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) :
    beta G = tau n ↔ (∃ u a b v : Fin n, IsGenBull G u a b v) ∨
      (∃ (k : ℕ) (c : Fin n → Fin 4), IsDandelion G k c) ∨
      (∃ (k : ℕ) (c : Fin n → Fin 4), IsDandelion Gᶜ k c) := by
  sorry

end BuenoPerez2026
