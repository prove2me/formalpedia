-- Prove2me | Theorems.hex_57.hex_e1.Thm_GlobalTheory_endBaseChangeMap_bijective
-- name    : GlobalTheory.endBaseChangeMap_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:05.652134+00:00
-- url     : https://prove2.me/theorems/57e1124d-bf45-5f4d-8681-a172f5cb7453
-- title:
--   Global Theory: end Base Change Map bijective
-- statement:
--   The Global Theory construction uses the end Base Change Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaBaseChange.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaBaseChange.lean#L18-L38

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
open GlobalTheory
open TensorProduct MulOpposite
variable (A S Λ : Type) [CommRing A] [CommRing S] [Algebra A S] [Ring Λ] [Algebra A Λ]

theorem GlobalTheory.endBaseChangeMap_bijective [Module.Free A Λ] [Module.Finite A Λ] :
    Bijective (endBaseChangeMap A S Λ) := by sorry
