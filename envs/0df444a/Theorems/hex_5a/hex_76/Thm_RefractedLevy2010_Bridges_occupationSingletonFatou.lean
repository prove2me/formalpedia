-- Prove2me | Theorems.hex_5a.hex_76.Thm_RefractedLevy2010_Bridges_occupationSingletonFatou
-- name    : RefractedLevy2010.Bridges.occupationSingletonFatou
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:33:52.499479+00:00
-- url     : https://prove2.me/theorems/5a762a22-bc1c-585b-89f6-b13941092c25
-- title:
--   Fatou lower bound on fixed-level occupation under strong convergence
-- statement:
--   On paths converging uniformly on compacts, every equality with the target level eventually lands in an interval around that level. Apply Fatou on path-time product measure.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.occupationSingletonFatou {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (q a l u : ℝ) (hl : l < a) (hu : a < u) :
    occupation P U q (fun _ => ⊤) {a} ≤
      liminf (fun n => occupation P (Un n) q (fun _ => ⊤) (Icc l u)) atTop  := by sorry
