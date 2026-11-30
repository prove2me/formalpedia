-- Prove2me | Theorems.hex_b9.hex_c4.Thm_GlobalTheory_sections_finite_flat_rank_of_finite_flat
-- name    : GlobalTheory.sections_finite_flat_rank_of_finite_flat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:35:30.579378+00:00
-- url     : https://prove2.me/theorems/b9c4b1cf-f09f-40ba-b913-931483b041a9
-- title:
--   Global Theory: sections finite flat rank of finite flat
-- statement:
--   The Global Theory construction uses the sections finite flat rank of finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlat.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlat.lean#L12-L31

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory

theorem GlobalTheory.sections_finite_flat_rank_of_finite_flat :
    ∀ (X T : Scheme.{0}) (p : X ⟶ T) [IsFinite p] [Flat p] (r : ℕ), (∀ t, p.finrank t = r) →
      ∀ (U : T.Opens), IsAffineOpen U → letI := (p.app U).hom.toAlgebra;
      Module.Finite Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧ Module.Flat Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧
        ∀ q : PrimeSpectrum Γ(T, U), Module.rankAtStalk Γ(X, p ⁻¹ᵁ U) q = r := by sorry
