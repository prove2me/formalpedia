-- Prove2me | Theorems.hex_5a.hex_bc.Thm_ErdosStraus242_fixed_denominator_divisor_iff
-- name    : ErdosStraus242.fixed_denominator_divisor_iff
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-01T21:06:45.162963+00:00
-- url     : https://prove2.me/theorems/5abccfda-7af2-57a8-ae04-d4ce7a5c8512
-- title:
--   A complete fixed-denominator divisor certificate for distinct Erdős–Straus triples
-- statement:
--   For positive integers $n,x,r$ with $n+r=4x$, put $b=nx$. A distinct positive representation of $4/n$ containing $x$ exists exactly when $b^2$ has a factor pair $d<e$ such that $r$ divides both $b+d$ and $b+e$ and neither quotient equals $x$. Every such certificate implies the mission's ordered Erdős–Straus property.
-- source:
--   Ricardo Marangoni Brandão Bueno, The Erdős–Straus equation with a fixed denominator, https://www.academia.edu/176400926/ ; auxiliary for Erdős Problem 242

import Mathlib
import Definitions.hex_c0.hex_0a.Def_ErdosStraus242

theorem ErdosStraus242.fixed_denominator_divisor_iff (n x r : ℕ) (hn : 0 < n) (hx : 0 < x) (hr : 0 < r) (hl : n + r = 4*x) :
    ((∃ y z : ℕ, 0 < y ∧ y < z ∧ x ≠ y ∧ x ≠ z ∧
      (4/n : ℚ) = 1/x + 1/y + 1/z) ↔ (∃ d e : ℕ, 0 < d ∧ d < e ∧ d*e = (n*x)^2 ∧
      r ∣ (n*x)+d ∧ r ∣ (n*x)+e ∧ x ≠ ((n*x)+d)/r ∧ x ≠ ((n*x)+e)/r)) ∧
    ((∃ d e : ℕ, 0 < d ∧ d < e ∧ d*e = (n*x)^2 ∧
      r ∣ (n*x)+d ∧ r ∣ (n*x)+e ∧ x ≠ ((n*x)+d)/r ∧ x ≠ ((n*x)+e)/r) → ErdosStraus242.IsErdosStraus n) := by sorry
