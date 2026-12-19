-- Prove2me | Theorems.hex_51.hex_c7.Thm_mo_107981
-- name    : mo_107981
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:20:15.414809+00:00
-- url     : https://prove2.me/theorems/51c7a782-5f2e-5303-8e2d-4775ea6812b3
-- title:
--   mo:107981
-- statement:
--   Lean 4.33.1 formalization of mo:107981.
-- source:
--   mo-107981

import Mathlib

theorem mo_107981 : ∀ p q s : ℝ, 0 < q*s → 0 ≤ 1-4*p*q*s^2 →
  let d := Real.sqrt (1-4*p*q*s^2)
  let lo := (1-d)/(2*q*s)
  let hi := (1+d)/(2*q*s)
  lo = p*s + q*s*lo^2 ∧ hi = p*s + q*s*hi^2 ∧ lo ≤ hi := by sorry
