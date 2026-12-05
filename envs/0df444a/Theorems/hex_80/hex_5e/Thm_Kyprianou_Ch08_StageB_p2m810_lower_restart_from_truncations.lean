-- Prove2me | Theorems.hex_80.hex_5e.Thm_Kyprianou_Ch08_StageB_p2m810_lower_restart_from_truncations
-- name    : Kyprianou.Ch08.StageB.p2m810_lower_restart_from_truncations
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:20:26.550579+00:00
-- url     : https://prove2.me/theorems/805e6647-7619-5bee-91b6-4d8f9145fc93
-- title:
--   Kyprianou.Ch08.StageB.p2m810_lower_restart_from_truncations
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch08.StageB.p2m810_lower_restart_from_truncations from oversized parent candidate c0afec13eb8dd9d2233ea3f6f8b0b82f23b34606c4bc58b2afd58cd94b1568e3.
-- source:
--   candidate-decomposition:ff9e45ce-98e3-5a9e-a605-5ec6d476c583:c0afec13eb8dd9d2233ea3f6f8b0b82f23b34606c4bc58b2afd58cd94b1568e3

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB
theorem p2m810_lower_restart_from_truncations
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (q x a ε b : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hε : 0 < ε) (hb : 0 < b) (hxb : x ≤ b)
    (hfin : ∀ n : ℕ,
      let u := fun ω => tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := fun ω => tauMinus (shifted D.X (x+ε)) 0 ω
      let r : Ω → ℝ≥0 := fun ω => match v ω with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      let lowerN := fun ω =>
        if v ω < u ω ∧ v ω ≤ n then
          discountedAt q (v ω) *
            discountedAt q (reflectedInfExit
              (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
        else 0
      let weightN := fun ω =>
        if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
      Integrable lowerN P ∧
        (∫ ω, lowerN ω ∂P) =
          (∫ ω, weightN ω ∂P) *
            (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P)) :
    let lower := fun ω =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if v < u then
        discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
      else 0
    Integrable lower P ∧
      (∫ ω, lower ω ∂P) =
        downBeforeUpExpectation P D.X q (x+ε) (b+ε) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by sorry
end Kyprianou.Ch08.StageB
