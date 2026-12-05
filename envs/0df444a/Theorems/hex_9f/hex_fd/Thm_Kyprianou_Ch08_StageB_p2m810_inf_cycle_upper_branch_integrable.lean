-- Prove2me | Theorems.hex_9f.hex_fd.Thm_Kyprianou_Ch08_StageB_p2m810_inf_cycle_upper_branch_integrable
-- name    : Kyprianou.Ch08.StageB.p2m810_inf_cycle_upper_branch_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T15:15:16.472747+00:00
-- url     : https://prove2.me/theorems/9ffd13c9-5910-5f35-9dbf-25d2d0671951
-- title:
--   Kyprianou.Ch08.StageB.p2m810_inf_cycle_upper_branch_integrable
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch08.StageB.p2m810_inf_cycle_upper_branch_integrable from oversized parent candidate f44d0735acf110653e717cb14ef63ecc786bc203eb72a4c2fa3c0a611eec48bf.
-- source:
--   candidate-decomposition:5878ce18-3aa5-48f4-8d02-516de4ccd7fc:f44d0735acf110653e717cb14ef63ecc786bc203eb72a4c2fa3c0a611eec48bf

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB
theorem p2m810_inf_cycle_upper_branch_integrable
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (q x ε b : ℝ) (hq : 0 ≤ q) (hε : 0 < ε)
    (hb : 0 < b) (hxb : x ≤ b) :
    Integrable
      (fun ω =>
        if tauPlus (shifted D.X (x+ε)) (b+ε) ω <
            tauMinus (shifted D.X (x+ε)) 0 ω
        then discountedAt q (tauPlus (shifted D.X (x+ε)) (b+ε) ω)
        else 0) P := by sorry
end Kyprianou.Ch08.StageB
