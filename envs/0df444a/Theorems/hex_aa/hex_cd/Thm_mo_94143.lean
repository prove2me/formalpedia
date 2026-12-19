-- Prove2me | Theorems.hex_aa.hex_cd.Thm_mo_94143
-- name    : mo_94143
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:18:23.181397+00:00
-- url     : https://prove2.me/theorems/aacd425b-31f0-5309-aea2-fc994a80fe79
-- title:
--   mo:94143
-- statement:
--   Lean 4.33.1 formalization of mo:94143.
-- source:
--   mo-94143

import Mathlib

theorem mo_94143 : (∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) ∧
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))) := by sorry
