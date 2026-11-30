-- Prove2me | Theorems.hex_b7.hex_2a.Thm_GlobalTheory_T_exists_path_formallySmooth_ring
-- name    : GlobalTheory.T.exists_path_formallySmooth_ring
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:30:17.791063+00:00
-- url     : https://prove2.me/theorems/b72a8e7f-8cca-51b7-be2e-ec5069943938
-- title:
--   T: exists path formally Smooth ring
-- statement:
--   The T construction uses the exists path formally Smooth ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPathFormallySmoothRingStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPathFormallySmoothRingStatement.lean#L10-L11

import Mathlib
import Definitions.hex_06.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPathFormallySmoothRing
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPathFormallySmoothRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_path_formallySmooth_ring : ∀ (A B R : Type) [CommRing A] [CommRing B] [CommRing R] [Algebra ℚ R] (π : B →+* A) (ε : A →+* B) (m : A →+* A) (β : B →+* R) (δ : A →+ R), π.FormallySmooth → ε.comp π = RingHom.id B → m.comp π = π → ε.comp m = ε → (∀ f ∈ RingHom.ker ε, m f - 2 * f ∈ RingHom.ker ε ^ 2) → (∀ f g, δ (f * g) = β (ε f) * δ g + β (ε g) * δ f) → (∀ a, δ (π a) = 0) → ∃ γ : A →+* PowerSeries R, γ.comp π = PowerSeries.C.comp β ∧ PowerSeries.constantCoeff.comp γ = β.comp ε ∧ (∀ f, PowerSeries.coeff 1 (γ f) = δ f) ∧ (PowerSeries.rescale 2).comp γ = γ.comp m := by sorry
