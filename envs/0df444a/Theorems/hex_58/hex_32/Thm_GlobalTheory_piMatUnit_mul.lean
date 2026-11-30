-- Prove2me | Theorems.hex_58.hex_32.Thm_GlobalTheory_piMatUnit_mul
-- name    : GlobalTheory.piMatUnit_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:13.105982+00:00
-- url     : https://prove2.me/theorems/58327100-c387-504e-9121-9339ad5911d7
-- title:
--   Global Theory: pi Mat Unit mul
-- statement:
--   The Global Theory construction uses the pi Mat Unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationsEqualTracesConjugate.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationsEqualTracesConjugate.lean#L12-L31

import Mathlib
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMulEqOfTraceEq
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.piMatUnit_mul {I : Type} [DecidableEq I] (m : ℕ) (τ τ' : I) (i j k l : Fin m) :
    piMatUnit m τ i j * piMatUnit m τ' k l =
      if τ = τ' ∧ j = k then piMatUnit m τ i l else 0 := by sorry
