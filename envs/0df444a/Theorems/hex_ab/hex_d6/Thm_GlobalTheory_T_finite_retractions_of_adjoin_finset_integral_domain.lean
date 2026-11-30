-- Prove2me | Theorems.hex_ab.hex_d6.Thm_GlobalTheory_T_finite_retractions_of_adjoin_finset_integral_domain
-- name    : GlobalTheory.T.finite_retractions_of_adjoin_finset_integral_domain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:26.932858+00:00
-- url     : https://prove2.me/theorems/abd63feb-dc24-495b-8953-49d7147d4850
-- title:
--   T: finite retractions of adjoin finset integral domain
-- statement:
--   The T construction uses the finite retractions of adjoin finset integral domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRetractionsOfAdjoinFinsetIntegralDomainStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRetractionsOfAdjoinFinsetIntegralDomainStatement.lean#L9-L10

import Mathlib
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRetractionsOfAdjoinFinsetIntegralDomain
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRetractionsOfAdjoinFinsetIntegralDomainStatement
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

theorem GlobalTheory.T.finite_retractions_of_adjoin_finset_integral_domain : ∀ (D T E : Type) [CommRing D] [IsDomain D] [CommRing T] [IsDomain T] [Algebra D T] [CommRing E] [Algebra D E] [Algebra.IsIntegral D E] (ι : T →ₐ[D] E) (F : Finset E), Algebra.adjoin D (Set.range ι ∪ (F : Set E)) = ⊤ → {χ : E →ₐ[D] T | χ.comp ι = AlgHom.id D T}.Finite := by sorry
