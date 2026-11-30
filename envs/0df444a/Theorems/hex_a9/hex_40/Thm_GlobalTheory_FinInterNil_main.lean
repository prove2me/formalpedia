-- Prove2me | Theorems.hex_a9.hex_40.Thm_GlobalTheory_FinInterNil_main
-- name    : GlobalTheory.FinInterNil.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:43:01.446901+00:00
-- url     : https://prove2.me/theorems/a940275f-e0e5-46fa-ad84-16b74190c079
-- title:
--   Fin Inter Nil: main
-- statement:
--   The Fin Inter Nil construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals.lean#L45-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals.lean#L45-L94

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_94.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals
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
open GlobalTheory GlobalTheory.FinInterNil

theorem GlobalTheory.FinInterNil.main : ∀ (D E : Type) [CommRing D] [IsDomain D] [CommRing E] [Algebra D E] (ι : Type)
    (X : Finset ι) (P : ι → Ideal E), (∀ i ∈ X, (P i).FG) →
    (∀ Q : Ideal E, Q.IsPrime → Q.comap (algebraMap D E) = ⊥ → (⨅ i ∈ X, P i) ≤ Q) →
    ∃ s : D, s ≠ 0 ∧ ∀ y ∈ (⨅ i ∈ X, P i), IsNilpotent (algebraMap D E s * y) := by sorry
