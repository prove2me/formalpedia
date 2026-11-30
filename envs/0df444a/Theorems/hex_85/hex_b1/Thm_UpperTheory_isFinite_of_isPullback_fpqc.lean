-- Prove2me | Theorems.hex_85.hex_b1.Thm_UpperTheory_isFinite_of_isPullback_fpqc
-- name    : UpperTheory.isFinite_of_isPullback_fpqc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:45.692057+00:00
-- url     : https://prove2.me/theorems/85b14fb7-d5ae-47c5-973c-ad87dd04ae2f
-- title:
--   Upper Theory: is Finite of is Pullback fpqc
-- statement:
--   The Upper Theory construction uses the is Finite of is Pullback fpqc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFiniteOfIsPullbackFpqc.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsFiniteOfIsPullbackFpqc.lean#L5-L18

import Mathlib
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_93.hex_68.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsFiniteOfIsPullbackFpqc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

theorem UpperTheory.isFinite_of_isPullback_fpqc :
    ∀ {X Y X' Y' : Scheme.{0}} (a : X' ⟶ X) (q : X' ⟶ Y') (p : X ⟶ Y) (t : Y' ⟶ Y), IsPullback a q p t → Surjective t → Flat t → QuasiCompact t → IsFinite q → IsFinite p := by sorry
