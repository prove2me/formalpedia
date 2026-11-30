-- Prove2me | Theorems.hex_78.hex_4e.Thm_GlobalTheory_baseChange_iInf
-- name    : GlobalTheory.baseChange_iInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:31:44.452476+00:00
-- url     : https://prove2.me/theorems/784e23e3-4e76-4c6a-aff7-54ab2ad61608
-- title:
--   Global Theory: base Change i Inf
-- statement:
--   The Global Theory construction uses the base Change i Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L53-L58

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

theorem GlobalTheory.baseChange_iInf {ι : Type*} [Finite ι] (A : ι → Submodule R V) :
    (⨅ i, A i).baseChange S = ⨅ i, (A i).baseChange S := by sorry
