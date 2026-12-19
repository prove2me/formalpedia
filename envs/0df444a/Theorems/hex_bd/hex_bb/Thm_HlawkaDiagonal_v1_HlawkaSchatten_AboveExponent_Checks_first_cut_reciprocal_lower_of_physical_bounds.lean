-- Prove2me | Theorems.hex_bd.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_first_cut_reciprocal_lower_of_physical_bounds
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.first_cut_reciprocal_lower_of_physical_bounds
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-18T07:08:45.817049+00:00
-- url     : https://prove2.me/theorems/bdbbf064-8906-5fc1-becb-12bc0ca2a8e9
-- title:
--   first_cut_reciprocal_lower_of_physical_bounds
-- statement:
--   The unchanged original support theorem HlawkaSchatten.AboveExponent.Checks.first_cut_reciprocal_lower_of_physical_bounds.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/FirstCutReciprocalClose.lean; Git blob 7f9f20c4b1c86677029d814de09f54f390f31cc3; source SHA-256 29c37a293fa89b931656f05933483a19ad7cf2d348202f4b296cdf6801c2fbb7; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
set_option autoImplicit false

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.first_cut_reciprocal_lower_of_physical_bounds {p : ℝ} (hpC : criticalExponent < p)
    (hpTop : p ≤ (16/5 : ℝ)) (X : SharpTriple p)
    (hN : ∀ i, (19/50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i))
    (hdiag : ∀ i, X.inputs i i ≤ 0) (hother : ∀ i m, m ≠ i → 0 ≤ X.inputs i m)
    (hW : ∀ m, 0 ≤ stationarityTotal X.inputs m)
    (hhead : ∀ i, 0 < stationarityPair X.inputs i i)
    (hTV : ∀ i, pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair X.inputs i m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i))) ≤ 17/25) :
    1/_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p ≤ sharpReciprocal p := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
