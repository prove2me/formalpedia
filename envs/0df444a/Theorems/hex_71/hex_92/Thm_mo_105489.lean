-- Prove2me | Theorems.hex_71.hex_92.Thm_mo_105489
-- name    : mo_105489
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-18T13:18:35.657369+00:00
-- url     : https://prove2.me/theorems/7192bcc9-e24a-5e60-990c-4621d6087c58
-- title:
--   mo:105489
-- statement:
--   Lean 4.33.1 formalization of mo:105489.
-- source:
--   mo-105489

import Mathlib

theorem mo_105489 : ∀ (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ) (f g : ℂ → ℂ),
    (∀ z ∈ w.source, DifferentiableAt ℂ w z) →
    (∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) →
    (∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) →
    ((∀ z ∈ w.source, g (w z) = (deriv w z) ^ (-(h : ℂ)) * f z) ↔
    (∀ u ∈ w.target, g u = (deriv w.symm u) ^ (h : ℂ) * f (w.symm u))) := by sorry
