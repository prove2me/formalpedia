-- Prove2me | Theorems.hex_a0.hex_7e.Thm_CoverDenseAlt_CoverDense_exists_spec
-- name    : CoverDenseAlt.CoverDense.exists_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:44.641394+00:00
-- url     : https://prove2.me/theorems/a07e011d-dca9-5c4f-93e5-2e47e250f437
-- title:
--   Cover Dense: exists spec
-- statement:
--   The Cover Dense construction uses the exists spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L14-L53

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

theorem CoverDenseAlt.CoverDense.exists_spec {B Ω σ : Type} [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field Ω] [Finite σ]
    (j : B →+* Ω) (hj : Function.Injective j) (u : σ → Ω) :
    ∃ q : B, q ≠ 0 ∧ ∀ (L : Type) [Field L] [NumberField L] (φ : B →+* L), φ q ≠ 0 →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L') (v : σ → L'),
        ∀ g : MvPolynomial σ B, eval₂Hom j u g = 0 → eval₂Hom (e.comp φ) v g = 0 := by sorry
