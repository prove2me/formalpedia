-- Prove2me | Theorems.hex_98.hex_2f.Thm_GlobalTheory_ChartCrit_openChart
-- name    : GlobalTheory.ChartCrit.openChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:15:37.205021+00:00
-- url     : https://prove2.me/theorems/982fcec7-9422-57d8-81a1-afc104e992bd
-- title:
--   Chart Crit: open Chart
-- statement:
--   The Chart Crit construction uses the open Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenChartOfSmoothFamilyGeomFibreInjective.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenChartOfSmoothFamilyGeomFibreInjective.lean#L20-L34

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyParamInjectiveOfGeomFiberInjectiStatement
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionOfMonoLiftSmallArtinExtensionsStatement
import Definitions.hex_83.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothInjectiveFamilyLiftsSmallArtinianStatement
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyOpenChartAffineFiniteTypeStatement
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyChartAffineOfChartFiniteTypeStatement
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyChartOfAffineParametersStatement
import Definitions.hex_71.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenChartOfSmoothFamilyGeomFibreInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartCrit

theorem GlobalTheory.ChartCrit.openChart : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), SmoothOfRelativeDimension g U.hom → Fam A M → FibInj A M → IsChart A M := by sorry
