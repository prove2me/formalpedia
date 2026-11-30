-- Prove2me | Theorems.hex_85.hex_96.Thm_GlobalTheory_T_reduced_finite_free_points_separate
-- name    : GlobalTheory.T.reduced_finite_free_points_separate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:25.091018+00:00
-- url     : https://prove2.me/theorems/85963b2b-c1b4-5f7d-b241-00aa32692c4d
-- title:
--   T: reduced finite free points separate
-- statement:
--   The T construction uses the reduced finite free points separate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteFreePointsSeparateStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedFiniteFreePointsSeparateStatement.lean#L7-L11

import Mathlib
import Definitions.hex_2b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparate
import Mathlib
import Definitions.hex_ec.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduced_finite_free_points_separate : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K] (r : R), r ≠ 0 →
    ∀ (C : Type) [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C]
      [Module.Finite (Localization.Away r) C] [Module.Free (Localization.Away r) C], IsReduced C →
      Finite (C →ₐ[R] K) ∧ ∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0 := by sorry
