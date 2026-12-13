-- Prove2me | Theorems.hex_4a.hex_4f.Thm_RefractedLevy2010_Bridges_simplePolynomialPartialFractions
-- name    : RefractedLevy2010.Bridges.simplePolynomialPartialFractions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:12.889647+00:00
-- url     : https://prove2.me/theorems/4a4fdcbd-5d0c-5cfd-8450-bc839c2968c8
-- title:
--   Exact simple-root rational partial fractions
-- statement:
--   Apply the barycentric Lagrange formula and identify nodal weights with inverse derivatives.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Polynomial Finset
open scoped BigOperators Polynomial
noncomputable section

theorem RefractedLevy2010.Bridges.simplePolynomialPartialFractions {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ)
    (hθ : Function.Injective θ) (P : ℝ[X]) (hP : P.degree < (Fintype.card ι : WithBot ℕ))
    (c : ℝ) (hc : c ≠ 0) (t : ℝ) (ht : ∀ i, t ≠ θ i) :
    let Q := C c * Lagrange.nodal Finset.univ θ
    P.eval t / Q.eval t =
      ∑ i, (P.eval (θ i) / Q.derivative.eval (θ i))/(t-θ i)  := by sorry
