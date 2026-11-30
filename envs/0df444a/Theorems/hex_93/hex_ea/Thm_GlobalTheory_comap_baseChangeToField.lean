-- Prove2me | Theorems.hex_93.hex_ea.Thm_GlobalTheory_comap_baseChangeToField
-- name    : GlobalTheory.comap_baseChangeToField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:32:28.07213+00:00
-- url     : https://prove2.me/theorems/93ea39cd-602d-564b-a739-94b52214a747
-- title:
--   Global Theory: comap base Change To Field
-- statement:
--   The Global Theory construction uses the comap base Change To Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L171-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/MapSpanBaseChangeEquivSubmoduleOf.lean#L171-L180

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

theorem GlobalTheory.comap_baseChangeToField (W : Submodule K V) :
    ((W.baseChange L).restrictScalars S).comap (baseChangeToField R K S L V) =
      (W.restrictScalars R).baseChange S := by sorry
