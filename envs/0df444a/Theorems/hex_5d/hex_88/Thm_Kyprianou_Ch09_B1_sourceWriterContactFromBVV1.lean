-- Prove2me | Theorems.hex_5d.hex_88.Thm_Kyprianou_Ch09_B1_sourceWriterContactFromBVV1
-- name    : Kyprianou.Ch09.B1.sourceWriterContactFromBVV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:31.942483+00:00
-- url     : https://prove2.me/theorems/5d88192d-b14b-51e5-8d1c-ae57ade46a44
-- title:
--   Exercise writer contact on the original bounded-variation source
-- statement:
--   Transfer the actual positive-discount Wiener–Hopf maximum to the original bounded-variation source and identify its writer rule with upward passage.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch09 Kyprianou.Ch09.B1
set_option autoImplicit false

/-- Recover the exact exercise writer rule on the real BV source, with no
drift-to-infinity condition and no need for an extra regularity hypothesis. -/

theorem Kyprianou.Ch09.B1.sourceWriterContactFromBVV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) :
    let σ := fun w => sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w = 0 ∧ v = (t : WithTop ℝ≥0)}
    AdmissibleStop F σ ∧
      ∀ᵐ w ∂P, σ w = tauPlus X x w ∧ (x = 0 → σ w = 0) ∧
        (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w → max x (pathSupAt X (↑t : WithTop ℝ≥0) w) = x) ∧
        ∀ t : ℝ≥0, σ w = (t : WithTop ℝ≥0) → X t w = max x (pathSupAt X (↑t : WithTop ℝ≥0) w) := by sorry
