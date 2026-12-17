-- Prove2me | Theorems.hex_7b.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_OrRef_one_mem_right
-- name    : GlobalTheory.CompanionTheory.Ar.OrRef.one_mem_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:53.128674+00:00
-- url     : https://prove2.me/theorems/7b8d55a9-3ec3-5557-acdd-a2ad077ea8a1
-- title:
--   Or Ref: one mem right
-- statement:
--   The Or Ref construction uses the one mem right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HasReferenceOfSandwichAllPrimes.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HasReferenceOfSandwichAllPrimes.lean#L48-L68

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapCompStatement
import Definitions.hex_42.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootTowerUniformHeightBoundStatement
import Definitions.hex_57.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCompareThirdStatement
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_fa.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HasReferenceOfSandwichAllPrimes
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrRef
open GlobalTheory.CompanionTheory.Ar.Cmp
variable {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  [∀ k, Fintype (ι₁ k)] [∀ k, Fintype (ι₂ k)] {Ω : Type} [Field Ω] {J : Type}

theorem GlobalTheory.CompanionTheory.Ar.OrRef.one_mem_right (y₁ : (Σ k, ι₁ k) → Ω) (y₂ : (Σ k, ι₂ k) → Ω) {k₁ : K₁} {k₂ : K₂}
    (e₁ : J ≃ ι₁ k₁) (e₂ : J ≃ ι₂ k₂) (h : ∀ a, y₁ ⟨k₁, e₁ a⟩ = y₂ ⟨k₂, e₂ a⟩)
    (d : K₁ ⊕ K₂ → ℤ) (hd₁ : d (Sum.inl k₁) = -1) (hd₂ : d (Sum.inr k₂) = 1)
    (hd : ∀ k, k ≠ Sum.inl k₁ → k ≠ Sum.inr k₂ → d k = 0) :
    (1 : Ω) ∈ chartLatNm (joinVec y₁ y₂) d 1 := by sorry
