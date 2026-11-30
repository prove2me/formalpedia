-- Prove2me | Theorems.hex_92.hex_25.Thm_UpperTheory_finite_kummerSelmer_of_charts
-- name    : UpperTheory.finite_kummerSelmer_of_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:12.489122+00:00
-- url     : https://prove2.me/theorems/9225fc90-706c-51b4-a873-98a513d640a4
-- title:
--   Upper Theory: finite kummer Selmer of charts
-- statement:
--   The Upper Theory construction uses the finite kummer Selmer of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOfCharts.lean#L10-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FiniteKummerSelmerOfCharts.lean#L10-L44

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_7a.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSpanKummerSelmerRepresentatives
import Definitions.hex_4f.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NoethSp
import Definitions.hex_f9.hex_2d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOnPrimeStratum
import Definitions.hex_26.hex_de.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FiniteKummerSelmerOfCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.finite_kummerSelmer_of_charts :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsFunctionField k K] (q : ℕ) [NeZero q], Charts k K q → FinCls q (SelAll k K q) := by sorry
