-- Prove2me | Theorems.hex_ac.hex_27.Thm_Prove2MeLaguerrePolyaCounterexample_full_counterexample
-- name    : Prove2MeLaguerrePolyaCounterexample.full_counterexample
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:23.424572+00:00
-- url     : https://prove2.me/theorems/ac27960e-39fe-50a0-87c6-ac6778e6e855
-- title:
--   The quartic witness satisfies every inequality
-- statement:
--   The polynomial z⁴+z²+1 has a nonreal root, is the product of four factors z+aᵢ, and for φ(z)=exp(−z⁴) every coefficient of the expansion in t of ∏φ(x+aᵢt) is real nonnegative for every real x. The real entire φ is outside the locally uniform closure of real-rooted real polynomials. [Original source](https://doi.org/10.2478/s11533-013-0269-x) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/csordas-vishnyakova/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/csordas-vishnyakova/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CsordasVishnyakova.lean)
-- source:
--   Csordas and Vishnyakova, The generalized Laguerre inequalities and functions in the Laguerre–Pólya class, Conjecture 3.6, p. 1649, https://doi.org/10.2478/s11533-013-0269-x

import Definitions.hex_af.hex_31.Def_Prove2MeLaguerrePolyaCounterexample

open Prove2MeLaguerrePolyaCounterexample

open scoped BigOperators

theorem Prove2MeLaguerrePolyaCounterexample.full_counterexample :
    Differentiable ℂ phi ∧ phi 0 = 1 ∧ (∀ x : ℝ, (phi x).im = 0) ∧
    (∃ w : ℂ, quartic.eval w = 0 ∧ w.im ≠ 0) ∧
    (∃ a : Fin 4 → ℂ, (∏ i, (Polynomial.X + Polynomial.C (a i))) = quartic ∧
      ∀ (k : ℕ) (x : ℝ), (coefficient a k x).im = 0 ∧ 0 ≤ (coefficient a k x).re) ∧
    ¬ LaguerrePolya phi := by sorry
