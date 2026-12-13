-- Prove2me | Theorems.hex_9f.hex_e8.Thm_RefractedLevy2010_Bridges_scaleFromExponentialResidues
-- name    : RefractedLevy2010.Bridges.scaleFromExponentialResidues
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:42.527619+00:00
-- url     : https://prove2.me/theorems/9fe8b5b4-a231-53d5-9793-0657f88637fd
-- title:
--   Identify the scale function as the exact signed exponential sum
-- statement:
--   Identify the scale function as the exact signed exponential sum.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.scaleFromExponentialResidues {ι : Type*} [Fintype ι] (W ψ : ℝ → ℝ) (q B : ℝ)
    (hW : IsScale ψ q W) (D θ : ι → ℝ)
    (hTail : ∀ p > B, 0 ≤ p ∧ q < ψ p ∧ (∀ i, θ i<p) ∧ (ψ p-q)⁻¹=∑ i,D i/(p-θ i)) :
    ∀ x ≥ (0:ℝ),W x=∑ i,D i*Real.exp (θ i*x)  := by sorry
