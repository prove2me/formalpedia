-- Prove2me | Theorems.hex_4a.hex_b8.Thm_GlobalTheory_baseChange_inf
-- name    : GlobalTheory.baseChange_inf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:22:58.797094+00:00
-- url     : https://prove2.me/theorems/4ab81771-e28b-4175-a1bb-bdb6baffd2ef
-- title:
--   Global Theory: base Change inf
-- statement:
--   The Global Theory construction uses the base Change inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L48-L51

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
variable [Module.Flat R S]

theorem GlobalTheory.baseChange_inf (A B : Submodule R V) :
    (A ⊓ B).baseChange S = A.baseChange S ⊓ B.baseChange S := by sorry
