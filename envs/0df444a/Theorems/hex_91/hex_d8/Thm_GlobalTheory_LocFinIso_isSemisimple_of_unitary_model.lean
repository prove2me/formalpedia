-- Prove2me | Theorems.hex_91.hex_d8.Thm_GlobalTheory_LocFinIso_isSemisimple_of_unitary_model
-- name    : GlobalTheory.LocFinIso.isSemisimple_of_unitary_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:47.851662+00:00
-- url     : https://prove2.me/theorems/91d8193c-b832-4703-803c-b5f2696a5a0e
-- title:
--   Loc Fin Iso: is Semisimple of unitary model
-- statement:
--   The Loc Fin Iso construction uses the is Semisimple of unitary model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficients.lean#L9-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficients.lean#L9-L84

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso
open scoped InnerProductSpace

theorem GlobalTheory.LocFinIso.isSemisimple_of_unitary_model {Mon : Type} [Monoid Mon] {N : Type} [AddCommGroup N]
    [Module (MonoidAlgebra ℂ Mon) N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Mon → E →ₗ[ℂ] E)
    (hU : ∀ κ x y, ⟪U κ x, U κ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : E →+ N) (hg : Function.Bijective g)
    (hint : ∀ κ (c : ℂ) e, MonoidAlgebra.single κ c • g e = g (c • U κ e)) :
    IsSemisimpleModule (MonoidAlgebra ℂ Mon) N := by sorry
