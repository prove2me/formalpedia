-- Prove2me | Theorems.hex_7b.hex_b4.Thm_GlobalTheory_T_height_eq_one_of_liesOver_height_one
-- name    : GlobalTheory.T.height_eq_one_of_liesOver_height_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:56.32112+00:00
-- url     : https://prove2.me/theorems/7bb4c188-7832-44f0-8a2b-966ad7cbdb6a
-- title:
--   T: height eq one of lies Over height one
-- statement:
--   The T construction uses the height eq one of lies Over height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureHeightEqOneOfLiesOverStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureHeightEqOneOfLiesOverStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightEqOneOfLiesOver
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_d7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureHeightEqOneOfLiesOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_eq_one_of_liesOver_height_one : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (A : Subalgebra k F) [IsFractionRing A F] (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → ∀ (p : Ideal A), p.IsPrime → p.height = 1 → ∀ Q : Ideal B, Q.IsPrime → (∀ a : A, ∀ b : B, (b : K) = algebraMap F K a → (b ∈ Q ↔ a ∈ p)) → Q.height = 1 := by sorry
