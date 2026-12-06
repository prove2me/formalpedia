-- Prove2me | Theorems.hex_50.hex_87.Thm_PvsNP_finite_stencil_rules_embed_in_positive_boolean_rules
-- name    : PvsNP.finite_stencil_rules_embed_in_positive_boolean_rules
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:59.085619+00:00
-- url     : https://prove2.me/theorems/50873217-c692-561d-9527-db638273677b
-- title:
--   Finite-stencil rules embed in positive Boolean rules
-- statement:
--   For any finite local update on an integer line, a Boolean rule given by a finite positive disjunctive normal form simulates it one step at a time. Encode each symbol as a block of width twice the alphabet size plus four. Positions zero and one in each block carry a marker, and exactly one even data position from four onwards carries the symbol. Every iteration on the encoded row is exactly the encoding of the corresponding finite-alphabet iteration.
-- source:
--   Positive finite-stencil block simulation by adjacent markers and one-hot symbol positions.

import Mathlib

theorem PvsNP.finite_stencil_rules_embed_in_positive_boolean_rules {n k : ℕ} (offsets : Fin k → ℤ) (next : (Fin k → Fin n) → Fin n) :
    let width : ℤ := 2 * n + 4
    let encode := fun (row : ℤ → Fin n) (x : ℤ) =>
      decide (x % width = 0 ∨ x % width = 1 ∨
        x % width = 2 * ((row (x / width)).val : ℤ) + 4)
    let source := fun (row : ℤ → Fin n) (x : ℤ) =>
      next (fun j => row (x + offsets j))
    ∃ terms : Finset (Finset ℤ), ∃ update : (ℤ → Bool) → (ℤ → Bool),
      (∀ row x, update row x = true ↔ ∃ term ∈ terms, ∀ j ∈ term, row (x + j) = true) ∧
      (∀ (row : ℤ → Fin n) (t : ℕ), (update^[t]) (encode row) = encode ((source^[t]) row)) := by sorry
