-- Prove2me | Theorems.hex_83.hex_a8.Thm_Kyprianou_Ch08_StageB_sourceInfimumCycleDiscountBoundsV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumCycleDiscountBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:03:53.050033+00:00
-- url     : https://prove2.me/theorems/83a89622-2fae-5948-8616-93c492c67994
-- title:
--   Expectation bounds for an infimum-reflected restart cycle
-- statement:
--   For a spectrally negative source process, the expected cycle payoff bounds the full reflected exit transform from below at an unchanged or higher cycle barrier, and from above when the cycle barrier plus the lower-passage tolerance does not exceed the full barrier.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_aa.hex_47.Thm_Kyprianou_Ch04_exercise49AllPathCadlagVersionV1
import Theorems.hex_5a.hex_d4.Thm_Kyprianou_Ch08_StageB_strictUpperClockMeasurableV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_14.hex_f8.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_finite_truncation
import Theorems.hex_80.hex_5e.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_from_truncations
import Theorems.hex_eb.hex_bd.Thm_Kyprianou_Ch08_StageB_infimumCyclePathDiscountBoundsV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumCycleDiscountBoundsV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (q x a ε b : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hε : 0 < ε) (hb : 0 < b) (hxb : x ≤ b) :
    let C := fun ω =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if u < v then discountedAt q u else
        if v < u then discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω) else 0
    let F := ∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P
    (a ≤ b → (∫ ω, C ω ∂P) ≤ F) ∧ (b+ε ≤ a → F ≤ (∫ ω, C ω ∂P)) := by sorry
