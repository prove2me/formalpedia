-- Prove2me | Theorems.hex_6d.hex_bc.Thm_CoverDenseAlt_CoverDense_aeval_eq_zero_of_spec
-- name    : CoverDenseAlt.CoverDense.aeval_eq_zero_of_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:44.987542+00:00
-- url     : https://prove2.me/theorems/6dbc86a5-4595-5308-b162-59651b21d36c
-- title:
--   Cover Dense: aeval eq zero of spec
-- statement:
--   The Cover Dense construction uses the aeval eq zero of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L55-L74

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts

theorem CoverDenseAlt.CoverDense.aeval_eq_zero_of_spec {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω L T : Type} [Field Ω]
    [Field L] [CommRing T] (j : T →+* Ω) (χ : T →+* L) (hker : ∀ g, j g = 0 → χ g = 0) (Y : (Σ k, ι k) → T)
    (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → L) (t : K → Ω) (ht : ∀ k, t k ≠ 0) (s : K → L)
    (hy : y = fun p => t p.1 * j (Y p)) (hz : z = fun p => s p.1 * χ (Y p)) :
    ∀ f ∈ mCoordIdeal y, aeval z f = 0 := by sorry
