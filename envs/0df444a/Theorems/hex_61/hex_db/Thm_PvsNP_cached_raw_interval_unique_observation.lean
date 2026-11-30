-- Prove2me | Theorems.hex_61.hex_db.Thm_PvsNP_cached_raw_interval_unique_observation
-- name    : PvsNP.cached_raw_interval_unique_observation
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:17:43.003946+00:00
-- url     : https://prove2.me/theorems/61db5461-0b4d-55f8-ba78-427458da55a1
-- title:
--   A one-way input cache gives each observed position one owner
-- statement:
--   A monotone input head observes its current cell before advancing or staying. The cache remains valid on a stay and becomes invalid on an advance. Between two time stamps, exactly the positions in the half-open interval from the starting position plus its cache-valid bit to the ending position plus its cache-valid bit are acquired. Each is acquired at exactly one step.
-- source:
--   Visit ownership in the movement-capped branching program replay.

import Lean.Elab.Tactic.Omega
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem PvsNP.cached_raw_interval_unique_observation
    (position : ℕ → ℕ) (cached advance : ℕ → Bool)
    (headStep : ∀ j, position (j + 1) = position j + (advance j).toNat)
    (cacheStep : ∀ j, cached (j + 1) = !advance j)
    (start stop i : ℕ) (ordered : start ≤ stop) :
    (position start + (cached start).toNat ≤ i ∧
      i < position stop + (cached stop).toNat) ↔
      ∃! j, start ≤ j ∧ j < stop ∧ cached j = false ∧ position j = i := by sorry
