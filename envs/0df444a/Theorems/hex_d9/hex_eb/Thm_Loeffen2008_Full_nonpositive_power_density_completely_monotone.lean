-- Prove2me | Theorems.hex_d9.hex_eb.Thm_Loeffen2008_Full_nonpositive_power_density_completely_monotone
-- name    : Loeffen2008.Full.nonpositive_power_density_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:11:36.467041+00:00
-- url     : https://prove2.me/theorems/d9eb4859-c276-552b-b32e-150e6e6e67de
-- title:
--   All-order derivative signs for nonpositive real powers
-- statement:
--   For l>0 and p≤0, the density l*x^p is smooth and completely monotone on the positive half-line, including p=0.
-- source:
--   Loeffen (2008), Section 5; direct all-order differentiation for arbitrary nonpositive real exponents.

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem Loeffen2008.Full.nonpositive_power_density_completely_monotone
    (l p : ℝ) (hl : 0 < l) (hp : p ≤ 0) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x p) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x p) (Ioi 0) x := by sorry
