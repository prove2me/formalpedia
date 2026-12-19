-- Prove2me | Theorems.hex_5a.hex_8b.Thm_UpperTheory_convex_separation_positive_distance
-- name    : UpperTheory.convex_separation_positive_distance
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:09:04.890291+00:00
-- url     : https://prove2.me/theorems/5a8b54d1-c09e-5fc3-b638-68ff74f8696e
-- title:
--   Upper Theory: convex separation positive distance
-- statement:
--   The Upper Theory construction uses the convex separation positive distance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/ConvexSeparationPositiveDistance.lean#L55-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeometricSideEstimates/ConvexSeparationPositiveDistance.lean#L55-L84

import Definitions.hex_21.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_ThStmt
import Definitions.hex_00.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_PositivityAtAllPlaces
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_RationalPointRetractionExistsCmDatum
import Definitions.hex_80.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_FinField
import Definitions.hex_91.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeometricSideEstimates_ConvexSeparationPositiveDistance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.V.Lit.Geo

theorem UpperTheory.convex_separation_positive_distance :
    ShortCol := by sorry
