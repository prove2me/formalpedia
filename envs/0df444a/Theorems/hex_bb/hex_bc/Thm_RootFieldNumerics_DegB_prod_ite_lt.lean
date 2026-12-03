-- Prove2me | Theorems.hex_bb.hex_bc.Thm_RootFieldNumerics_DegB_prod_ite_lt
-- name    : RootFieldNumerics.DegB.prod_ite_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:33:44.246158+00:00
-- url     : https://prove2.me/theorems/bbbcc9cf-b53e-5539-b9e2-d6175d68d571
-- title:
--   Deg B: prod ite lt
-- statement:
--   The Deg B construction uses the prod ite lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L101-L105

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_5e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelLogIntegralFormulaStatement
import Definitions.hex_f5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RationalWeightIntegralCoeffsStatement
import Definitions.hex_9e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CurveDegreeLinearNefConeStatement
import Definitions.hex_5a.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionDivisorSupportStatement
import Definitions.hex_53.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionBoundStatement
import Definitions.hex_e5.hex_5a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TowerRationalWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.DegB
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem RootFieldNumerics.DegB.prod_ite_lt {R : Type*} [CommMonoid R] (x y : R) (e i : ℕ) (hi : i ≤ e) :
    ∏ k : Fin e, (if (k : ℕ) < i then x else y) = x ^ i * y ^ (e - i) := by sorry
