-- Prove2me | Theorems.hex_b0.hex_32.Thm_RootFieldNumerics_DegB_eff_prod
-- name    : RootFieldNumerics.DegB.eff_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:34:00.568463+00:00
-- url     : https://prove2.me/theorems/b0322b09-e4fd-5eac-ab39-941415611831
-- title:
--   Deg B: eff prod
-- statement:
--   The Deg B construction uses the eff prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L128-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L128-L159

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
variable (hK : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.KleimanNefFStatement)
  (hE : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
    ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement ℚ ι)
  (hS : ReciprocityTheory.ChartRestriction.G.Geo.DivSuppArithStatement) (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
include hK hE hS hII

theorem RootFieldNumerics.DegB.eff_prod (M : RootModel Ψ N) (e : ℕ) (he : dimFl Ψ N = e + 1) (lam : Fin e → Wt Ψ N) (s : Fin e → ℚ)
    (hr : ∀ k, IsRatWt (lam k)) (hnef : ∀ k, M.NefGen (lam k) (s k)) (nu : Wt Ψ N) (hnu : M.EffDiff nu) :
    0 ≤ M.geoFun ((∏ k, linA (lam k) (s k)) * linA nu (-1)) := by sorry
