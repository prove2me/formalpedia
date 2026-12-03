-- Prove2me | Theorems.hex_a0.hex_f5.Thm_RootFieldNumerics_DegB_geo_mixed
-- name    : RootFieldNumerics.DegB.geo_mixed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:34:00.314171+00:00
-- url     : https://prove2.me/theorems/a0f5170a-8072-529a-9e95-5cb40de0d0b4
-- title:
--   Deg B: geo mixed
-- statement:
--   The Deg B construction uses the geo mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean#L79-L91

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

theorem RootFieldNumerics.DegB.geo_mixed (II : IntersectionSystem) (hII : IsFullIntersectionSystem II) (M : RootModel Ψ N) (D : ℕ)
    (hD : dimFl Ψ N = D) (lam : Fin D → Wt Ψ N) (s : Fin D → ℝ) (q : Fin D → ℕ)
    (n : Fin D → Option (Ψ × Fin N) → ℤ) (hn : ∀ k j, (n k j : ℝ) = q k * M.coef (lam k) (s k) j) :
    ptsIntegral M.P (fun k z => Real.log ((combLine (M.line 1) (n k)).h z)) (fun _ => 1) =
      (M.δ * ∏ k, (q k : ℝ)) * M.geoFun (∏ k, linA (lam k) (s k)) := by sorry
