-- Prove2me | Theorems.hex_ab.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Top_zhang_upper_bound_root_model
-- name    : GlobalTheory.CompanionTheory.Ar.Top.zhang_upper_bound_root_model
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:10:41.325172+00:00
-- url     : https://prove2.me/theorems/ab865f88-19c2-5a7e-9d08-bf26d4ecfe9d
-- title:
--   Top: zhang upper bound root model
-- statement:
--   The Top construction uses the zhang upper bound root model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ZhangUpperBoundDensePoints.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/ZhangUpperBoundDensePoints.lean#L18-L49

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_40.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelArithIntersectionFormulaStatement
import Definitions.hex_5e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelLogIntegralFormulaStatement
import Definitions.hex_ec.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelPointHeightDegreeStatement
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelCurveDegreeNefStatement
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelSemipositiveConjStatement
import Definitions.hex_f5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RationalWeightIntegralCoeffsStatement
import Definitions.hex_bb.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ZhangUpperBoundDensePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.zhang_upper_bound_root_model : SuccessiveMinimaUpperBound → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N) (t : ℝ) (lam : Wt Ψ N) (s : ℚ) (e : ℝ) (F : Set (Ideal (MRing M.ι))), IsRatWt lam → M.Semipos t lam s → M.NefFib lam s → IsZariskiDense M.P F → (∀ W ∈ F, M.IsPt W ∧ M.ht II t lam s W ≤ e) → M.arFun II t (linA lam s ^ (dimFl Ψ N + 1)) ≤ ((dimFl Ψ N : ℝ) + 1) * e * M.geoFun (linA lam s ^ dimFl Ψ N) := by sorry
