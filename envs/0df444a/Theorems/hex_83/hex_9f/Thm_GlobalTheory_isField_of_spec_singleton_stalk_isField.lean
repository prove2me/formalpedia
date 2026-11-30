-- Prove2me | Theorems.hex_83.hex_9f.Thm_GlobalTheory_isField_of_spec_singleton_stalk_isField
-- name    : GlobalTheory.isField_of_spec_singleton_stalk_isField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:04.991111+00:00
-- url     : https://prove2.me/theorems/839fdc58-d2bd-5933-a557-3cad7dcf9854
-- title:
--   Global Theory: is Field of spec singleton stalk is Field
-- statement:
--   The Global Theory construction uses the is Field of spec singleton stalk is Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldOfUniquePrimeStalk.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldOfUniquePrimeStalk.lean#L6-L25

import Mathlib
import Definitions.hex_b0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldOfUniquePrimeStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.isField_of_spec_singleton_stalk_isField :
    ∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) →
      IsField ((Spec R).presheaf.stalk q) → IsField R := by sorry
