-- Prove2me | Theorems.hex_72.hex_12.Thm_CoverDenseAlt_CoverDense_exists_form
-- name    : CoverDenseAlt.CoverDense.exists_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:02:53.468321+00:00
-- url     : https://prove2.me/theorems/721239de-5218-5373-a6d9-6d5185238261
-- title:
--   Cover Dense: exists form
-- statement:
--   The Cover Dense construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L177-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L177-L204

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem CoverDenseAlt.CoverDense.exists_form {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hy : Birational y)
    (q : affRing y c) (hq : q ≠ 0) :
    ∃ F : MRing ι, (∃ a, IsMultiHomog F a) ∧ F ∉ mCoordIdeal y ∧ ∀ (L : Type) [Field L],
      ∀ w ∈ ptsOver L (mCoordIdeal y), aeval w F ≠ 0 → (∀ k, w ⟨k, c k⟩ ≠ 0) ∧
        ∃ φ : affRing y c →+* L, φ q ≠ 0 ∧ ∀ p, φ (affEl y c p) = w p / w ⟨p.1, c p.1⟩ := by sorry
