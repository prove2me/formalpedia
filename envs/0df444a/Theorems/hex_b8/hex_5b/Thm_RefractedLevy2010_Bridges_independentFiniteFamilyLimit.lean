-- Prove2me | Theorems.hex_b8.hex_5b.Thm_RefractedLevy2010_Bridges_independentFiniteFamilyLimit
-- name    : RefractedLevy2010.Bridges.independentFiniteFamilyLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:58.249715+00:00
-- url     : https://prove2.me/theorems/b85bef61-3d60-5ff3-b594-d85974b9d89d
-- title:
--   An almost-sure coordinatewise finite-family limit retains independence
-- statement:
--   An almost-sure coordinatewise finite-family limit retains independence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ComplexConjugate
noncomputable section

theorem RefractedLevy2010.Bridges.independentFiniteFamilyLimit {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → ι → Ω → ℝ) (G : ι → Ω → ℝ)
    (hF : ∀ n i,AEMeasurable (F n i) P) (hG : ∀ i,AEMeasurable (G i) P)
    (hI : ∀ n,iIndepFun (F n) P)
    (hLim : ∀ i,∀ᵐ ω ∂P,Tendsto (fun n => F n i ω) atTop (𝓝 (G i ω))) :
    iIndepFun G P  := by sorry
