-- Prove2me | Theorems.hex_53.hex_70.Thm_GlobalTheory_OrthoMetric_isHolTo_exp
-- name    : GlobalTheory.OrthoMetric.isHolTo_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:23.386962+00:00
-- url     : https://prove2.me/theorems/53704ab7-5ca3-50b8-8bb2-2bbdc4a41e2b
-- title:
--   Ortho Metric: is Hol To exp
-- statement:
--   The Ortho Metric construction uses the is Hol To exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/UnifMetricScalar.lean#L162-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/UnifMetricScalar.lean#L162-L175

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_29.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ImDiagEqTrace
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.OrthoMetric
open GlobalTheory.ArchMetricCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}

theorem GlobalTheory.OrthoMetric.isHolTo_exp {σ : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)} (F : FamilyUnif Xo σ ty) (i : Fin F.n)
    {P : (F.Di i).La →+ (Fin g → ℂ)} (hP : IsPeriod (F.Di i) ty P) :
    IsHolTo Set.univ fun z => (F.ex i P z).left := by sorry
