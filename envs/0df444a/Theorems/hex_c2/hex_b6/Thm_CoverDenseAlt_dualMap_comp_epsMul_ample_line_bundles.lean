-- Prove2me | Theorems.hex_c2.hex_b6.Thm_CoverDenseAlt_dualMap_comp_epsMul_ample_line_bundles
-- name    : CoverDenseAlt.dualMap_comp_epsMul_ample_line_bundles
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:57.281147+00:00
-- url     : https://prove2.me/theorems/c2b6103f-d892-5b4f-b8bb-13807c7dfde3
-- title:
--   Cover Dense Alt: dual Map comp eps Mul ample line bundles
-- statement:
--   The Cover Dense Alt construction uses the dual Map comp eps Mul ample line bundles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TangentVectorExtendsOverIntegers.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/TangentVectorExtendsOverIntegers.lean#L18-L20

import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9f.hex_5b.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TangentVectorExtendsOverIntegers
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt

theorem CoverDenseAlt.dualMap_comp_epsMul_ample_line_bundles {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (s : R) :
    (dualMap f).comp (GlobalTheory.CompanionTheory.Ar.epsMul s) = (GlobalTheory.CompanionTheory.Ar.epsMul (f s)).comp (dualMap f) := by sorry
