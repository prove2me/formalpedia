-- Prove2me | Theorems.hex_c0.hex_29.Thm_GlobalTheory_BasicOpenLocalExtension_exists_projective_cover
-- name    : GlobalTheory.BasicOpenLocalExtension.exists_projective_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:04.871846+00:00
-- url     : https://prove2.me/theorems/c02950a0-b4bc-5c0f-b135-44ec0e7d2fc9
-- title:
--   Basic Open Local Extension: exists projective cover
-- statement:
--   The Basic Open Local Extension construction uses the exists projective cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L303-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L303-L412

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.BasicOpenLocalExtension.exists_projective_cover (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ Sp R) [IsProper f] :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (U : X.Opens),
      IsProjOver (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U) := by sorry
