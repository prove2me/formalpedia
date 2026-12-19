-- Prove2me | Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TopBase_base_setting_of_good_origin
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TopBase.base_setting_of_good_origin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T02:40:27.928482+00:00
-- url     : https://prove2.me/theorems/bb8d1670-7e32-571a-a598-cd70451475c8
-- title:
--   Top Base: base setting of good origin
-- statement:
--   The Top Base construction uses the base setting of good origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BaseSettingOfGoodTower.lean#L45-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BaseSettingOfGoodTower.lean#L45-L106

import Mathlib
import Definitions.hex_f7.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasBaseDegreeSettingStrict
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_cb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionGenericBoundStatement
import Definitions.hex_03.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CorrectedWeightRegularizationStatement
import Definitions.hex_ea.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspWeightRegularisationsTiedStatement
import Definitions.hex_01.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginIntersectionTowerStatement
import Definitions.hex_d4.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFinalEstimateStatement
import Definitions.hex_0a.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseSettingOfGoodTower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TopBase

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TopBase.base_setting_of_good_origin : ∀ Ch Cu : ℝ, NineGeoU Ch Cu → Out.WeilSt → PB.AgreementPos → PB.Proportional → Cmp.CmpSt → Top.Given → PtsIntegrableStatement → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (D.p + D.q)) (o : Top.GoodOrigin Y T) (II : IntersectionSystem), Top.IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.p → 1 ≤ D.q → D.q ≤ D.p → T.bad.card ≤ 4 * Fintype.card (CMType H) * (D.p + D.q) ^ 2 → ∀ B : ℕ, 4 * Fintype.card (CMType H) * (D.p + D.q) ^ 2 ≤ B → ∀ a, T.HasBaseDegreeSettingStrict II Ch Cu (hostRd E) (hostLval H) B a := by sorry
