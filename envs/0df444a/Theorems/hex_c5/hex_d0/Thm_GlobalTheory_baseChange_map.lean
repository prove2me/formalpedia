-- Prove2me | Theorems.hex_c5.hex_d0.Thm_GlobalTheory_baseChange_map
-- name    : GlobalTheory.baseChange_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:31.024816+00:00
-- url     : https://prove2.me/theorems/c5d05e0b-800a-5659-a29b-8af50e51c25e
-- title:
--   Global Theory: base Change map
-- statement:
--   The Global Theory construction uses the base Change map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L12-L16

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

theorem GlobalTheory.baseChange_map (f : V →ₗ[R] V') (A : Submodule R V) :
    (A.map f).baseChange S = (A.baseChange S).map (f.baseChange S) := by sorry
