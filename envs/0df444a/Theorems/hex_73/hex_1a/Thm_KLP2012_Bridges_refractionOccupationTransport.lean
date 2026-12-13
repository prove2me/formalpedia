-- Prove2me | Theorems.hex_73.hex_1a.Thm_KLP2012_Bridges_refractionOccupationTransport
-- name    : KLP2012.Bridges.refractionOccupationTransport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:34:49.943275+00:00
-- url     : https://prove2.me/theorems/731a2336-0674-590a-af78-883e01b4fdab
-- title:
--   Transport the exact killed occupation across a measure-preserving completion and almost-sure path repair
-- statement:
--   Transport the exact killed occupation across a measure-preserving completion and almost-sure path repair.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.refractionOccupationTransport {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ}
    (f : Ω' → Ω) (hf : MeasurePreserving f Q P)
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hm : Measurable (Function.uncurry U))
    (hC : ∀ ω t, ContinuousWithinAt (fun s=>U s ω) (Ici t) t)
    (V : ℝ≥0 → Ω' → ℝ) (hV : ∀ᵐ ω ∂Q,∀ t : ℝ≥0,V t ω=U t (f ω))
    (q b : ℝ) :
    occupation Q V q (lower V 0) (Ioi b)=occupation P U q (lower U 0) (Ioi b)  := by sorry
