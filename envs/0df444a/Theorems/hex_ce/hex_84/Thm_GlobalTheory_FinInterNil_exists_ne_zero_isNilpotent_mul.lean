-- Prove2me | Theorems.hex_ce.hex_84.Thm_GlobalTheory_FinInterNil_exists_ne_zero_isNilpotent_mul
-- name    : GlobalTheory.FinInterNil.exists_ne_zero_isNilpotent_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:38.291189+00:00
-- url     : https://prove2.me/theorems/ce84608c-3cec-5fac-bc45-8781dce93ebc
-- title:
--   Fin Inter Nil: exists ne zero is Nilpotent mul
-- statement:
--   The Fin Inter Nil construction uses the exists ne zero is Nilpotent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals.lean#L9-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroIsNilpotentMulFiniteInfFgIdeals.lean#L9-L43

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

theorem GlobalTheory.FinInterNil.exists_ne_zero_isNilpotent_mul {D E : Type} [CommRing D] [IsDomain D] [CommRing E]
    [Algebra D E] (y : E)
    (hy : ∀ Q : Ideal E, Q.IsPrime → Q.comap (algebraMap D E) = ⊥ → y ∈ Q) :
    ∃ t : D, t ≠ 0 ∧ IsNilpotent (algebraMap D E t * y) := by sorry
