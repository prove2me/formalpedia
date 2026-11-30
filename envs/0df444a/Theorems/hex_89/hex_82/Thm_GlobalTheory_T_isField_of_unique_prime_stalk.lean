-- Prove2me | Theorems.hex_89.hex_82.Thm_GlobalTheory_T_isField_of_unique_prime_stalk
-- name    : GlobalTheory.T.isField_of_unique_prime_stalk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:46.016507+00:00
-- url     : https://prove2.me/theorems/89820087-fca6-42bb-adcd-39ab7769b287
-- title:
--   T: is Field of unique prime stalk
-- statement:
--   The T construction uses the is Field of unique prime stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldOfUniquePrimeStalkStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldOfUniquePrimeStalkStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldOfUniquePrimeStalk
import Mathlib
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldOfUniquePrimeStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isField_of_unique_prime_stalk : ∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) → IsField ((Spec R).presheaf.stalk q) → IsField R := by sorry
