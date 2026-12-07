-- Prove2me | Theorems.hex_a0.hex_db.Thm_GlobalTheory_T_affine_vector_bundle_section_separation
-- name    : GlobalTheory.T.affine_vector_bundle_section_separation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:04:11.406834+00:00
-- url     : https://prove2.me/theorems/a0db51a2-ae2b-52de-a1ed-2e515db06c17
-- title:
--   T: affine vector bundle section separation
-- statement:
--   The T construction uses the affine vector bundle section separation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineVectorBundleSectionSeparationStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineVectorBundleSectionSeparationStatement.lean#L8-L10

import Mathlib
import Definitions.hex_df.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparation
import Mathlib
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.affine_vector_bundle_section_separation : ∀ (X : Scheme.{0}) [IsAffine X] (F : X.Modules) (r : ℕ), GlobalTheory.VB.IsVB F r →
    ∀ z : Γ(F, ⊤), (∀ L : F ⟶ GlobalTheory.structureModule X, L.app ⊤ z = 0) → z = 0 := by sorry
