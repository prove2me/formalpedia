-- Prove2me | Theorems.hex_c9.hex_13.Thm_GlobalTheory_T_points_of_scheme_over_artinian_fibre_product
-- name    : GlobalTheory.T.points_of_scheme_over_artinian_fibre_product
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:10.213798+00:00
-- url     : https://prove2.me/theorems/c9133e05-0bdd-47f4-bb52-34254bb0d5c1
-- title:
--   T: points of scheme over artinian fibre product
-- statement:
--   The T construction uses the points of scheme over artinian fibre product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProductStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProductStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct
import Mathlib
import Definitions.hex_c8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.points_of_scheme_over_artinian_fibre_product : ∀ (P R₁ R₂ R₀ : CommRingCat.{0}) (f₁ : P ⟶ R₁) (f₂ : P ⟶ R₂) (g₁ : R₁ ⟶ R₀) (g₂ : R₂ ⟶ R₀), IsPullback f₁ f₂ g₁ g₂ → IsLocalRing P → IsArtinianRing P → Function.Surjective g₁ → Function.Surjective g₂ → ∀ (Y Y₁ Y₂ Y₀ : Scheme.{0}) (p : Y ⟶ Spec P) (p₁ : Y₁ ⟶ Spec R₁) (p₂ : Y₂ ⟶ Spec R₂) (p₀ : Y₀ ⟶ Spec R₀) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂), IsPullback j₁ p₁ p (Spec.map f₁) → IsPullback j₂ p₂ p (Spec.map f₂) → IsPullback i₁ p₀ p₁ (Spec.map g₁) → i₁ ≫ j₁ = i₂ ≫ j₂ → (∀ y : Y, (∃ y₁, j₁ y₁ = y) ∨ ∃ y₂, j₂ y₂ = y) ∧ ∀ (y₁ : Y₁) (y₂ : Y₂), j₁ y₁ = j₂ y₂ → ∃ y₀ : Y₀, i₁ y₀ = y₁ ∧ i₂ y₀ = y₂ := by sorry
