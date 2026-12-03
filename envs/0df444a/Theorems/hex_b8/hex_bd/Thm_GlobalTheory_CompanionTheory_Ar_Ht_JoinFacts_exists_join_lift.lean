-- Prove2me | Theorems.hex_b8.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_exists_join_lift
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.exists_join_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:00:42.948281+00:00
-- url     : https://prove2.me/theorems/b8bdfa30-18cf-5129-9786-2ba9f5b5a7db
-- title:
--   Join Facts: exists join lift
-- statement:
--   The Join Facts construction uses the exists join lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JoinModelPointsProject.lean#L155-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JoinModelPointsProject.lean#L155-L220

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
import Definitions.hex_88.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsValuationSubringExtension
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Theorems.hex_65.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_X
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_one homog_zero homog_mul homog_add homog_neg homog_X aeval_scale
  mem_mCoordIdeal_of_aeval_eq_zero)
variable {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} [∀ k, Fintype (ι₁ k)]
  [∀ k, Fintype (ι₂ k)] {Ω L : Type} [Field Ω] [Field L]

theorem GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts.exists_join_lift [IsAlgClosed L] (y : (Σ k, ι₁ k) → Ω) (b : (Σ k, ι₂ k) → Ω) (hb : ∀ k, ∃ i, b ⟨k, i⟩ ≠ 0)
    (w : (Σ k, ι₁ k) → L) (hw : w ∈ ptsOver L (mCoordIdeal y)) :
    ∃ z ∈ ptsOver L (mCoordIdeal (joinVec y b)), (fun p => z (joinInl ι₁ ι₂ p)) = w := by sorry
