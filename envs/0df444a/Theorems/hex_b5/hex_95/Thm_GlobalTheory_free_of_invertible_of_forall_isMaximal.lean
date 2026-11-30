-- Prove2me | Theorems.hex_b5.hex_95.Thm_GlobalTheory_free_of_invertible_of_forall_isMaximal
-- name    : GlobalTheory.free_of_invertible_of_forall_isMaximal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:49.219334+00:00
-- url     : https://prove2.me/theorems/b595397f-2030-4462-85cc-2ef4cac3a28d
-- title:
--   Global Theory: free of invertible of forall is Maximal
-- statement:
--   The Global Theory construction uses the free of invertible of forall is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L68-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L68-L135

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PrimeSpectrum
open GlobalTheory
variable {R : Type} [CommRing R]

theorem GlobalTheory.free_of_invertible_of_forall_isMaximal
    (hR : ∀ P : Ideal R, P.IsPrime → P.IsMaximal) (M : Type) [AddCommGroup M] [Module R M]
    (hM : Module.Invertible R M) : Module.Free R M := by sorry
