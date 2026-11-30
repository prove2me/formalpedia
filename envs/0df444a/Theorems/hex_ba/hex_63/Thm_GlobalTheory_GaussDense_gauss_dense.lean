-- Prove2me | Theorems.hex_ba.hex_63.Thm_GlobalTheory_GaussDense_gauss_dense
-- name    : GlobalTheory.GaussDense.gauss_dense
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:57.447898+00:00
-- url     : https://prove2.me/theorems/ba632efb-e5d1-4b6c-a654-9d45d8c3f725
-- title:
--   Gauss Dense: gauss dense
-- statement:
--   The Gauss Dense construction uses the gauss dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialMultiplesDense.lean#L13-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianPolynomialMultiplesDense.lean#L13-L44

import Mathlib
import Definitions.hex_df.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticLowerBoundStatement
import Definitions.hex_45.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialMultipleInSubmoduleStatement
import Definitions.hex_a7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialDensityStatement
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartzStatement
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartzStatement
import Definitions.hex_4e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSchwartzMultipleNonvanishingStatement
import Definitions.hex_d2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open GlobalTheory GlobalTheory.GaussDense

theorem GlobalTheory.GaussDense.gauss_dense : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ), g ∈ N →
    (∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) →
    Dense (N : Set (SchwartzMap V ℂ)) := by sorry
