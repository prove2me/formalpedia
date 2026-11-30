-- Prove2me | Theorems.hex_9a.hex_11.Thm_UpperTheory_exists_eval_roots_symmetric_eq_algebraMap
-- name    : UpperTheory.exists_eval_roots_symmetric_eq_algebraMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:22:29.646014+00:00
-- url     : https://prove2.me/theorems/9a11db14-173b-46f3-b3c3-14f326480d36
-- title:
--   Upper Theory: exists eval roots symmetric eq algebra Map
-- statement:
--   The Upper Theory construction uses the exists eval roots symmetric eq algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsEvalRootsSymmetricEqAlgebraMap.lean#L6-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsEvalRootsSymmetricEqAlgebraMap.lean#L6-L44

import Mathlib
import Definitions.hex_5a.hex_a0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsEvalRootsSymmetricEqAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial

theorem UpperTheory.exists_eval_roots_symmetric_eq_algebraMap :
    ∀ (A : Type) [CommRing A] (N : ℕ) (g : A[X]) (F : MvPolynomial (Fin N) A), F.IsSymmetric → ∃ a : A, ∀ (S : Type) [CommRing S] [Algebra A S] (x : Fin N → S), g.map (algebraMap A S) = ∏ i, (X - C (x i)) → MvPolynomial.aeval x F = algebraMap A S a := by sorry
