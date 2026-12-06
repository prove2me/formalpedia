-- Prove2me | Theorems.hex_bb.hex_02.Thm_GlobalTheory_ZH_GeoExist_hasGeo_of_hasU
-- name    : GlobalTheory.ZH.GeoExist.hasGeo_of_hasU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:55:20.371043+00:00
-- url     : https://prove2.me/theorems/bb0216ee-b669-5adf-982a-7a2a6a7af3db
-- title:
--   Geo Exist: has Geo of has U
-- statement:
--   The Geo Exist construction uses the has Geo of has U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasGeometricTestOfHasUniformisedTest.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/HasGeometricTestOfHasUniformisedTest.lean#L33-L42

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_68.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisSectionsModKStatement
import Definitions.hex_00.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelAdaptedBasisIsModelWithSeriesStatement
import Definitions.hex_16.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrixStatement
import Definitions.hex_1f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisRowsHaveClassWeightStatement
import Definitions.hex_91.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestLatticeEqSpanModelSectionsStatement
import Definitions.hex_1f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGeometricTestOfHasUniformisedTest
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoExist

theorem GlobalTheory.ZH.GeoExist.hasGeo_of_hasU : GlobalTheory.UT.LL → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real), S.Big → ρ.HasU → ρ.HasGeo := by sorry
