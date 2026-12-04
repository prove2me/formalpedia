-- Prove2me | Theorems.hex_54.hex_9d.Thm_GlobalTheory_BasicOpenLocalExtension_chow_integral
-- name    : GlobalTheory.BasicOpenLocalExtension.chow_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:04.231776+00:00
-- url     : https://prove2.me/theorems/549d4a0b-7845-5474-a8c4-42a9f4d99ee0
-- title:
--   Basic Open Local Extension: chow integral
-- statement:
--   The Basic Open Local Extension construction uses the chow integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L414-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemBasicOpenOfMemClosure.lean#L414-L418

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

theorem GlobalTheory.BasicOpenLocalExtension.chow_integral : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (X : Scheme.{0})
    [IsIntegral X] (f : X ⟶ Sp R) [IsProper f],
    ∃ (X' : Scheme.{0}) (π : X' ⟶ X) (U : X.Opens),
      IsProjOver (π ≫ f) ∧ (U : Set X).Nonempty ∧ IsIso (π ∣_ U) := by sorry
