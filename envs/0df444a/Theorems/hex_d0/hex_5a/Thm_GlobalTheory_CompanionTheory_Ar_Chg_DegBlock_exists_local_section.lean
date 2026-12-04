-- Prove2me | Theorems.hex_d0.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_exists_local_section
-- name    : GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.exists_local_section
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:01:11.213464+00:00
-- url     : https://prove2.me/theorems/d05aa943-a6ad-52c9-8d5f-3573feb986dc
-- title:
--   Deg Block: exists local section
-- statement:
--   The Deg Block construction uses the exists local section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L149-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogResolutionReindexed.lean#L149-L216

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_d1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatementStatement
import Definitions.hex_a3.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexedStatement
import Definitions.hex_5b.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelationStatement
import Definitions.hex_db.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitRootAnalyticStatement
import Definitions.hex_83.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindexStatement
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]

theorem GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.exists_local_section {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀)
    (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (d : ℕ)
    (hy : ∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) (hprime : (mCoordIdeal y₀).IsPrime) (hB₀ : Birational y₀)
    (hfin : letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) (hd : 0 < d) :
    ∃ (G : MRing J₀) (a : K₀ → ℕ), IsMultiHomog G a ∧ G ∉ mCoordIdeal y₀ ∧
      ∀ z ∈ mcPts (mCoordIdeal y), ∀ w₀ ∈ mcPts (mCoordIdeal y₀), SameOrbit (fun p => z (blkV bk bx p)) w₀ →
        eval w₀ (map (Int.castRingHom ℂ) G) ≠ 0 →
        ∃ (V : Set ((Σ k, J₀ k) → ℂ)) (V' : Set ((Σ k, J k) → ℂ)) (f : ((Σ k, J₀ k) → ℂ) → (Σ k, J k) → ℂ),
          IsOpen V ∧ w₀ ∈ V ∧ IsOpen V' ∧ z ∈ V' ∧ AnalyticOnNhd ℂ f V ∧
            ∀ z'' ∈ V' ∩ mcPts (mCoordIdeal y), ∀ w ∈ V ∩ mcPts (mCoordIdeal y₀),
              SameOrbit (fun p => z'' (blkV bk bx p)) w → SameOrbit (f w) z'' := by sorry
