-- Prove2me | Theorems.hex_5b.hex_e1.Thm_Loeffen2008_Full_negative_exponential_completely_monotone
-- name    : Loeffen2008.Full.negative_exponential_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:04:20.447262+00:00
-- url     : https://prove2.me/theorems/5be167b7-c4d1-585f-be64-eeb6d8db210e
-- title:
--   All-order derivative signs for negative exponential densities
-- statement:
--   For positive beta, the function exp(-beta*x) is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; direct all-order differentiation of an exponential factor.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem Loeffen2008.Full.negative_exponential_completely_monotone
    (β : ℝ) (hβ : 0 < β) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => Real.exp (-β*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n *
        iteratedDerivWithin n (fun x : ℝ => Real.exp (-β*x)) (Ioi 0) x := by sorry
