-- Prove2me | Theorems.hex_d4.hex_b0.Thm_GlobalTheory_isClopen_basicOpen_of_forall_isMaximal
-- name    : GlobalTheory.isClopen_basicOpen_of_forall_isMaximal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:00.68533+00:00
-- url     : https://prove2.me/theorems/d4b04794-aad5-508b-bb5f-535801a0db3b
-- title:
--   Global Theory: is Clopen basic Open of forall is Maximal
-- statement:
--   The Global Theory construction uses the is Clopen basic Open of forall is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L33-L48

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

theorem GlobalTheory.isClopen_basicOpen_of_forall_isMaximal
    (hR : ∀ P : Ideal R, P.IsPrime → P.IsMaximal) (a : R) :
    IsClopen ((basicOpen a : TopologicalSpace.Opens (PrimeSpectrum R)) : Set (PrimeSpectrum R)) := by sorry
