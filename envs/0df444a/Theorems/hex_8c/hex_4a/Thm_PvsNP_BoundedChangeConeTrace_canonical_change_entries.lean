-- Prove2me | Theorems.hex_8c.hex_4a.Thm_PvsNP_BoundedChangeConeTrace_canonical_change_entries
-- name    : PvsNP.BoundedChangeConeTrace.canonical_change_entries
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:01:23.952103+00:00
-- url     : https://prove2.me/theorems/8c4a3b27-e621-5dc7-b1c6-71d575f04ac5
-- title:
--   A radius-one backward cone has a unique valid trace of changes
-- statement:
--   Fix an arbitrary deterministic radius-one local update on a line, an initial state for every integer position, a finite horizon, and a query position. The backward cone contains the positions at distance at most the remaining time from the query. A change entry at position x and tick t is optional. When present it gives the new state at time t+1. Decode a column starting from its initial state, keeping its old state at each absent entry. Require the decoded states to satisfy the update at every positive time inside the cone. Require an entry to be present exactly when that cell is inside the cone at time t+1 and its decoded state changes, and to carry the actual decoded new state. Prove that there is exactly one such assignment of change entries.
-- source:
--   Canonical change-list formulation of the column-compatibility method in Proposition 6 of Nicolas Ollinger and Guillaume Theyssier, Freezing, Bounded-Change and Convergent Cellular Automata, https://dmtcs.episciences.org/articles/9004/download#page=15.

import Mathlib

set_option autoImplicit false

theorem PvsNP.BoundedChangeConeTrace.canonical_change_entries {A : Type} [DecidableEq A]
    (rule : A → A → A → A) (seed : ℤ → A) (horizon : ℕ) (center : ℤ) :
    ∃! entries : ℤ → ℕ → Option A,
      let within := fun (t : ℕ) (x : ℤ) =>
        (t : ℤ) + center - x ≤ (horizon : ℤ) ∧ (t : ℤ) + x - center ≤ (horizon : ℤ)
      let decode := fun (x : ℤ) (t : ℕ) =>
        Nat.rec (seed x) (fun s prior => (entries x s).getD prior) t
      (∀ t x, within (t+1) x →
        decode x (t+1) = rule (decode (x-1) t) (decode x t) (decode (x+1) t)) ∧
      (∀ x t, entries x t =
        if within (t+1) x ∧ decode x (t+1) ≠ decode x t then some (decode x (t+1))
        else none) := by sorry
