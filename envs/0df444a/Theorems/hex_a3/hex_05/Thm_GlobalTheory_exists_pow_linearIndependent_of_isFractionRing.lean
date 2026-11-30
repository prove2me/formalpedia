-- Prove2me | Theorems.hex_a3.hex_05.Thm_GlobalTheory_exists_pow_linearIndependent_of_isFractionRing
-- name    : GlobalTheory.exists_pow_linearIndependent_of_isFractionRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:06:28.870417+00:00
-- url     : https://prove2.me/theorems/a30545c5-69b7-5a86-8ea3-b2be82c91dda
-- title:
--   Global Theory: exists pow linear Independent of is Fraction Ring
-- statement:
--   The Global Theory construction uses the exists pow linear Independent of is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLinearIndependentOfIsFractionRing.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLinearIndependentOfIsFractionRing.lean#L7-L48

import Mathlib
import Definitions.hex_3f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLinearIndependentOfIsFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open IntermediateField
open GlobalTheory

theorem GlobalTheory.exists_pow_linearIndependent_of_isFractionRing (O F : Type) [CommRing O] [Field F]
    [NumberField F] [Algebra O F] [IsFractionRing O F] :
    ∃ α : O, LinearIndependent ℚ (fun i : Fin (Module.finrank ℚ F) => algebraMap O F (α ^ (i : ℕ))) := by sorry
