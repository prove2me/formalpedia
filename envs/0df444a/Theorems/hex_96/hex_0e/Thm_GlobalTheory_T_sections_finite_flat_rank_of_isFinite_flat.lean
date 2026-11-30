-- Prove2me | Theorems.hex_96.hex_0e.Thm_GlobalTheory_T_sections_finite_flat_rank_of_isFinite_flat
-- name    : GlobalTheory.T.sections_finite_flat_rank_of_isFinite_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:36:30.458746+00:00
-- url     : https://prove2.me/theorems/960ea3e3-14b9-4d9b-bab8-ec3561e2a52a
-- title:
--   T: sections finite flat rank of is Finite flat
-- statement:
--   The T construction uses the sections finite flat rank of is Finite flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsFiniteFlatRankOfFiniteFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlat
import Mathlib
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sections_finite_flat_rank_of_isFinite_flat : ∀ (X T : Scheme.{0}) (p : X ⟶ T) [IsFinite p] [Flat p] (r : ℕ), (∀ t, p.finrank t = r) → ∀ (U : T.Opens), IsAffineOpen U → letI := (p.app U).hom.toAlgebra; Module.Finite Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧ Module.Flat Γ(T, U) Γ(X, p ⁻¹ᵁ U) ∧ ∀ q : PrimeSpectrum Γ(T, U), Module.rankAtStalk Γ(X, p ⁻¹ᵁ U) q = r := by sorry
