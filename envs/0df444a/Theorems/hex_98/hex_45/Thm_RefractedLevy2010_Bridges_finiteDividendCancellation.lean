-- Prove2me | Theorems.hex_98.hex_45.Thm_RefractedLevy2010_Bridges_finiteDividendCancellation
-- name    : RefractedLevy2010.Bridges.finiteDividendCancellation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:43:10.554701+00:00
-- url     : https://prove2.me/theorems/9845816b-f9f3-5866-b5d1-e29c47058e5e
-- title:
--   Exact pole-based cancellation in the finite dividend formula
-- statement:
--   Exact pole-based cancellation in the finite dividend formula.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Finset
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.finiteDividendCancellation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D θ : ι → ℝ) (E ρ : κ → ℝ) (δ q F b x : ℝ)
    (hδ : δ ≠ 0) (hDiff : ∀ i j,θ i ≠ ρ j)
    (hRoot : ∀ i,δ*θ i*(∑ j,E j/(ρ j-θ i))=1)
    (hZero : ∑ j,E j/ρ j = 1/q) :
    ( (∑ i,D i*Real.exp (θ i*x)) + δ * ∑ j,∑ i,
      E j*D i*θ i*(Real.exp (θ i*x)-Real.exp (θ i*b)*Real.exp (ρ j*(x-b)))/(θ i-ρ j))/F -
      δ * ∑ j,E j/ρ j*(Real.exp (ρ j*(x-b))-1) =
    δ/q+δ*∑ j,((∑ i,E j/(ρ j-θ i)*D i*θ i*Real.exp (θ i*b))/F-E j/ρ j)*
      Real.exp (ρ j*(x-b))  := by sorry
