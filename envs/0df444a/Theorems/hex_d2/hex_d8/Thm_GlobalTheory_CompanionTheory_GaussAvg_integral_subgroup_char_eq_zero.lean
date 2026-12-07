-- Prove2me | Theorems.hex_d2.hex_d8.Thm_GlobalTheory_CompanionTheory_GaussAvg_integral_subgroup_char_eq_zero
-- name    : GlobalTheory.CompanionTheory.GaussAvg.integral_subgroup_char_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:52:18.94929+00:00
-- url     : https://prove2.me/theorems/d2d8efb0-dca8-5aed-a993-2b5306e3b762
-- title:
--   Gauss Avg: integral subgroup char eq zero
-- statement:
--   The Gauss Avg construction uses the integral subgroup char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerBoundQuadraticExtension.lean#L29-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerBoundQuadraticExtension.lean#L29-L53

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_2f.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussAvg
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.GaussAvg.integral_subgroup_char_eq_zero (μ : Measure G) [μ.IsAddHaarMeasure] (M : AddSubgroup G)
    (hMo : IsOpen (M : Set G)) (g : G → Circle)
    (hg : ∀ r s, g (r + s) = g r * g s) {r₀ : G} (hr₀ : r₀ ∈ M) (hne : g r₀ ≠ 1) :
    ∫ r in (M : Set G), (g r : ℂ) ∂μ = 0 := by sorry
