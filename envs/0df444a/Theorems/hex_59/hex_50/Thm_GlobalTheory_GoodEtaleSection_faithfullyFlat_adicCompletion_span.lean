-- Prove2me | Theorems.hex_59.hex_50.Thm_GlobalTheory_GoodEtaleSection_faithfullyFlat_adicCompletion_span
-- name    : GlobalTheory.GoodEtaleSection.faithfullyFlat_adicCompletion_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:45:39.332675+00:00
-- url     : https://prove2.me/theorems/59509920-dcdc-5927-b1c2-28bf255e847c
-- title:
--   Good Etale Section: faithfully Flat adic Completion span
-- statement:
--   The Good Etale Section construction uses the faithfully Flat adic Completion span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfullyFlatAdicCompletionSpan.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaithfullyFlatAdicCompletionSpan.lean#L8-L22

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

theorem GlobalTheory.GoodEtaleSection.faithfullyFlat_adicCompletion_span (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (t : R) (ht : t ∈ maximalIdeal R) :
    Module.FaithfullyFlat R (AdicCompletion (Ideal.span {t}) R) := by sorry
