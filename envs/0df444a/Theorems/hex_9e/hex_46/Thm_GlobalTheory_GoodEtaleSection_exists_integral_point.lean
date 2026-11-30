-- Prove2me | Theorems.hex_9e.hex_46.Thm_GlobalTheory_GoodEtaleSection_exists_integral_point
-- name    : GlobalTheory.GoodEtaleSection.exists_integral_point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:47.1167+00:00
-- url     : https://prove2.me/theorems/9e46bd1d-d54d-5bd2-a7af-ce4d0d6e16dc
-- title:
--   Good Etale Section: exists integral point
-- statement:
--   The Good Etale Section construction uses the exists integral point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfullyFlatAdicCompletionSpan.lean#L28-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfullyFlatAdicCompletionSpan.lean#L28-L56

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfullyFlatAdicCompletionSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodEtaleSection

theorem GlobalTheory.GoodEtaleSection.exists_integral_point (A R C : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R] [CommRing C] [Algebra R C] (ρ : R →+* A) (hint : Algebra.IsIntegral R C)
    (s : C →+* FractionRing A) (hs : s.comp (algebraMap R C) = (algebraMap A (FractionRing A)).comp ρ) :
    ∃ g : C →+* A, (algebraMap A (FractionRing A)).comp g = s ∧ g.comp (algebraMap R C) = ρ := by sorry
