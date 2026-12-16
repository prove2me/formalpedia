-- Prove2me | Theorems.hex_b6.hex_81.Thm_GlobalTheory_LogDerProj_mem_logSub
-- name    : GlobalTheory.LogDerProj.mem_logSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:26:18.587921+00:00
-- url     : https://prove2.me/theorems/b68109df-a90e-5ce7-9be3-27cfb81b5bb9
-- title:
--   Log Der Proj: mem log Sub
-- statement:
--   The Log Der Proj construction uses the mem log Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtLAlgebraMap.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtLAlgebraMap.lean#L18-L19

import Mathlib
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpen
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDerProj

theorem GlobalTheory.LogDerProj.mem_logSub {k A : Type} [CommRing k] [CommRing A] (φ : k →+* A) (J : Ideal A) (D : Derivation ℤ A A) :
    D ∈ logSub φ J ↔ (∀ a, D (φ a) = 0) ∧ ∀ g ∈ J, D g ∈ J := by sorry
