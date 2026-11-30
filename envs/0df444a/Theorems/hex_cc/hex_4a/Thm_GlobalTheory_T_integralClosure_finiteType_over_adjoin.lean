-- Prove2me | Theorems.hex_cc.hex_4a.Thm_GlobalTheory_T_integralClosure_finiteType_over_adjoin
-- name    : GlobalTheory.T.integralClosure_finiteType_over_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:55:42.930931+00:00
-- url     : https://prove2.me/theorems/cc4a0620-b048-59f7-a5c3-3eaef36d7b87
-- title:
--   T: integral Closure finite Type over adjoin
-- statement:
--   The T construction uses the integral Closure finite Type over adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureFiniteTypeOfCharZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralClosureFiniteTypeOfCharZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureFiniteTypeOfCharZero
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_c3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureFiniteTypeOfCharZeroStatement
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

theorem GlobalTheory.T.integralClosure_finiteType_over_adjoin : ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → Algebra.FiniteType k B := by sorry
