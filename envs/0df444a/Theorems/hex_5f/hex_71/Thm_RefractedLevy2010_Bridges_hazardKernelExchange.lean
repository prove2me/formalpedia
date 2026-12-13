-- Prove2me | Theorems.hex_5f.hex_71.Thm_RefractedLevy2010_Bridges_hazardKernelExchange
-- name    : RefractedLevy2010.Bridges.hazardKernelExchange
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:42:17.321375+00:00
-- url     : https://prove2.me/theorems/5f7125ab-a3b5-5e22-a84d-99ea79f9f521
-- title:
--   Exchange an integrable jump hazard and its spatial operator
-- statement:
--   Exchange an integrable jump hazard and its spatial operator.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.hazardKernelExchange (F : ℝ → ℝ → ℝ) (k A : ℝ → ℝ)
    (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : Integrable (fun p : ℝ × ℝ => k p.1*F p.1 p.2*A p.2) (μ.prod ν)) :
    Integrable (fun x => k x*(∫ y,F x y*A y ∂ν)) μ ∧
      Integrable (fun y => A y*(∫ x,k x*F x y ∂μ)) ν ∧
      (∫ y,A y*(∫ x,k x*F x y ∂μ) ∂ν) =
        ∫ x,k x*(∫ y,F x y*A y ∂ν) ∂μ  := by sorry
