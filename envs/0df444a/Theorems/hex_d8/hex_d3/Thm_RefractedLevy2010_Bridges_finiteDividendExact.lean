-- Prove2me | Theorems.hex_d8.hex_d3.Thm_RefractedLevy2010_Bridges_finiteDividendExact
-- name    : RefractedLevy2010.Bridges.finiteDividendExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:50.308535+00:00
-- url     : https://prove2.me/theorems/d8d363c7-74d7-59f5-a5b3-7de5eb51bc0a
-- title:
--   Exact dividend formula for finite exponential scale sums
-- statement:
--   Exact dividend formula for finite exponential scale sums.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set RefractedLevy2010
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.finiteDividendExact {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D θ : ι → ℝ) (E ρ : κ → ℝ) (δ q r b x F : ℝ)
    (hδ : 0 < δ) (hq : 0 < q) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hDiff : ∀ i j,θ i ≠ ρ j) (hρ : ∀ j,ρ j≠0)
    (W V : ℝ → ℝ) (hW : ∀ t ≥ 0,W t=∑ i,D i*Real.exp (θ i*t))
    (hV : ∀ t ≥ 0,V t=∑ j,E j*Real.exp (ρ j*t))
    (hV0 : ∀ t < 0,V t=0)
    (hF : F = r*Real.exp (r*b)*tailLaplace (deriv W) r b)
    (hRoot : ∀ i,δ*θ i*(∑ j,E j/(ρ j-θ i))=1)
    (hZero : ∑ j,E j/ρ j = 1/q) :
    dividendFormula W V q δ b r x =
    if x ≤ b then (∑ i,D i*Real.exp (θ i*x))/F else
      δ/q+δ*∑ j,((∑ i,E j/(ρ j-θ i)*D i*θ i*Real.exp (θ i*b))/F-E j/ρ j)*
        Real.exp (ρ j*(x-b))  := by sorry
