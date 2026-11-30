-- Prove2me | Theorems.hex_58.hex_4d.Thm_GlobalTheory_Shin_rootSum_minpoly_pow_eq_sum
-- name    : GlobalTheory.Shin.rootSum_minpoly_pow_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:51.126568+00:00
-- url     : https://prove2.me/theorems/584d695f-5c79-4d5f-a99d-5eb63c8c78c4
-- title:
--   Shin: root Sum minpoly pow eq sum
-- statement:
--   The Shin construction uses the root Sum minpoly pow eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMinpolyPowEqSum.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMinpolyPowEqSum.lean#L8-L15

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMinpolyPowEqSum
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
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.rootSum_minpoly_pow_eq_sum : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (m l : ℕ)
    (α : AlgebraicClosure F), 0 < m → α ^ (Nat.card F ^ m - 1) = 1 →
    rootSum θ l (minpoly F α ^ (m / (minpoly F α).natDegree)) =
      ∑ a ∈ Finset.range m, θ α ^ (l * Nat.card F ^ a) := by sorry
