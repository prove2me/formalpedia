-- Prove2me | Theorems.hex_69.hex_15.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_path_upper_bound
-- name    : Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_upper_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:15:42.421864+00:00
-- url     : https://prove2.me/theorems/6915c4de-f2ed-51c2-a431-d27913e4768e
-- title:
--   Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_upper_bound
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch08.StageB.p2m810_inf_cycle_path_upper_bound from oversized parent candidate 0333a79a6f9124213d0230382911c08e2b9ae943900f5411ec2aecafadaa4a96.
-- source:
--   candidate-decomposition:89e6ef1b-ec79-406b-ae65-701fa182fc7b:0333a79a6f9124213d0230382911c08e2b9ae943900f5411ec2aecafadaa4a96

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB
theorem p2m810_inf_cycle_path_upper_bound
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q x a : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (ε : ℝ) (hε : 0 < ε) (hεa : ε < a) :
    let C := fun (b : ℝ) (ω : Ω) =>
      let u := tauPlus (shifted D.X (x+ε)) (b+ε) ω
      let v := tauMinus (shifted D.X (x+ε)) 0 ω
      let r : ℝ≥0 := match v with
        | ⊤ => 0
        | (s : ℝ≥0) => s
      if u < v then discountedAt q u else
        if v < u then discountedAt q v *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r+t) w - D.X r w) 0 a ω)
        else 0
    let F := ∫ ω, discountedAt q (reflectedInfExit D.X x a ω) ∂P
    x ≤ a-ε → F ≤ ∫ ω, C (a-ε) ω ∂P := by sorry
end Kyprianou.Ch08.StageB
