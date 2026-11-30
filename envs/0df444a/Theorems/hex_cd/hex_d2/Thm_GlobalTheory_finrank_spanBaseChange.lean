-- Prove2me | Theorems.hex_cd.hex_d2.Thm_GlobalTheory_finrank_spanBaseChange
-- name    : GlobalTheory.finrank_spanBaseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:34:08.081604+00:00
-- url     : https://prove2.me/theorems/cdd2b829-10a0-5060-8717-58f5dc5e0efc
-- title:
--   Global Theory: finrank span Base Change
-- statement:
--   The Global Theory construction uses the finrank span Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L220-L223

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
variable {R : Type*} (K S L : Type*) [CommRing R] [Field K] [CommRing S] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra S L]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
variable [Algebra R S] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L]
variable [IsFractionRing R K] [FaithfulSMul S L]
variable [Module.Flat R S]

theorem GlobalTheory.finrank_spanBaseChange [NoZeroDivisors S] [FaithfulSMul R S] (M : Submodule R V) :
    Module.finrank S (spanBaseChange K S L M) = Module.finrank R M := by sorry
