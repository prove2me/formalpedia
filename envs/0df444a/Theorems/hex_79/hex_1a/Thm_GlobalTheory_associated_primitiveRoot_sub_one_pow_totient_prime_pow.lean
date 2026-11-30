-- Prove2me | Theorems.hex_79.hex_1a.Thm_GlobalTheory_associated_primitiveRoot_sub_one_pow_totient_prime_pow
-- name    : GlobalTheory.associated_primitiveRoot_sub_one_pow_totient_prime_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:07:30.529894+00:00
-- url     : https://prove2.me/theorems/791a8412-f51f-5d0c-9a04-eb41c8c6b42f
-- title:
--   Global Theory: associated primitive Root sub one pow totient prime pow
-- statement:
--   The Global Theory construction uses the associated primitive Root sub one pow totient prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationPrimitiveRootPrimePowSubOne.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalizedValuationPrimitiveRootPrimePowSubOne.lean#L8-L21

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial IsDiscreteValuationRing

theorem GlobalTheory.associated_primitiveRoot_sub_one_pow_totient_prime_pow {O : Type} [CommRing O] [IsDomain O]
    {l k : ℕ} (hl : l.Prime) {ζ : O} (hζ : IsPrimitiveRoot ζ (l ^ (k + 1))) :
    Associated ((ζ - 1) ^ Nat.totient (l ^ (k + 1))) (l : O) := by sorry
