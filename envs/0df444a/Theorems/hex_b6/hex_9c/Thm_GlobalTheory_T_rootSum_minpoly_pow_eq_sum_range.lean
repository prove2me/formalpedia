-- Prove2me | Theorems.hex_b6.hex_9c.Thm_GlobalTheory_T_rootSum_minpoly_pow_eq_sum_range
-- name    : GlobalTheory.T.rootSum_minpoly_pow_eq_sum_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:26.7789+00:00
-- url     : https://prove2.me/theorems/b69cac03-f1d0-4652-87fc-cd5cc0760f0c
-- title:
--   T: root Sum minpoly pow eq sum range
-- statement:
--   The T construction uses the root Sum minpoly pow eq sum range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMinpolyPowEqSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMinpolyPowEqSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMinpolyPowEqSum
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_8a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMinpolyPowEqSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rootSum_minpoly_pow_eq_sum_range : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (m l : ℕ) (α : AlgebraicClosure F), 0 < m → α ^ (Nat.card F ^ m - 1) = 1 → rootSum θ l (minpoly F α ^ (m / (minpoly F α).natDegree)) = ∑ a ∈ Finset.range m, θ α ^ (l * Nat.card F ^ a) := by sorry
