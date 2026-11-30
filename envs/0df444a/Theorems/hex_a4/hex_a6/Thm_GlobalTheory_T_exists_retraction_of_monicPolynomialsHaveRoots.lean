-- Prove2me | Theorems.hex_a4.hex_a6.Thm_GlobalTheory_T_exists_retraction_of_monicPolynomialsHaveRoots
-- name    : GlobalTheory.T.exists_retraction_of_monicPolynomialsHaveRoots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:28.291293+00:00
-- url     : https://prove2.me/theorems/a4a6446b-1991-54a7-99fb-1bc74d65627f
-- title:
--   T: exists retraction of monic Polynomials Have Roots
-- statement:
--   The T construction uses the exists retraction of monic Polynomials Have Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRootsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRootsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRoots
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRootsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_retraction_of_monicPolynomialsHaveRoots : ∀ (D T E : Type) [CommRing D] [IsDomain D] [CommRing T] [IsDomain T] [Algebra D T] [Algebra.IsIntegral D T] [CommRing E] [Algebra D E] [Algebra.IsIntegral D E], AIC T → ∀ (ι : T →ₐ[D] E) (Q : Ideal E), Q.IsPrime → Q.comap (algebraMap D E) = ⊥ → ∃ χ : E →ₐ[D] T, χ.comp ι = AlgHom.id D T ∧ RingHom.ker χ = Q := by sorry
