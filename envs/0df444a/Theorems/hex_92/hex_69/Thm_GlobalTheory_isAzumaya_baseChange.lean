-- Prove2me | Theorems.hex_92.hex_69.Thm_GlobalTheory_isAzumaya_baseChange
-- name    : GlobalTheory.isAzumaya_baseChange
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:21:29.199486+00:00
-- url     : https://prove2.me/theorems/926997ac-5408-4cb8-8e03-61ec5a9b1a5a
-- title:
--   Global Theory: is Azumaya base Change
-- statement:
--   The Global Theory construction uses the is Azumaya base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaBaseChange.lean#L69-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaBaseChange.lean#L69-L100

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

theorem GlobalTheory.isAzumaya_baseChange [IsAzumaya A Λ] [Module.Free A Λ] :
    IsAzumaya S (S ⊗[A] Λ) := by sorry
