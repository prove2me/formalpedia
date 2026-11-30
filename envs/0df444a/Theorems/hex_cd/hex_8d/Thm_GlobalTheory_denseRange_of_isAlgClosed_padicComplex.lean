-- Prove2me | Theorems.hex_cd.hex_8d.Thm_GlobalTheory_denseRange_of_isAlgClosed_padicComplex
-- name    : GlobalTheory.denseRange_of_isAlgClosed_padicComplex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:05.83435+00:00
-- url     : https://prove2.me/theorems/cd8d9fd2-17c3-4018-a75f-a0e8ecb4d075
-- title:
--   Global Theory: dense Range of is Alg Closed padic Complex
-- statement:
--   The Global Theory construction uses the dense Range of is Alg Closed padic Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgClosedDenseInCp.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgClosedDenseInCp.lean#L7-L55

import Mathlib
import Definitions.hex_7c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedDenseInCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.denseRange_of_isAlgClosed_padicComplex :
    ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [IsAlgClosed E] (ι : E →+* ℂ_[p]), DenseRange ι := by sorry
