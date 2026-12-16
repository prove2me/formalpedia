-- Prove2me | Theorems.hex_d3.hex_4d.Thm_GlobalTheory_T_finiteAdeleAwayFromP_eq_zero_of_divisible_coprime
-- name    : GlobalTheory.T.finiteAdeleAwayFromP_eq_zero_of_divisible_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:02:10.337018+00:00
-- url     : https://prove2.me/theorems/d34d3126-f847-5b78-ad54-fe0fd4bc90b5
-- title:
--   T: finite Adele Away From P eq zero of divisible coprime
-- statement:
--   The T construction uses the finite Adele Away From P eq zero of divisible coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement.lean#L12-L13

import Mathlib
import Definitions.hex_31.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprime
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_ce.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdeleAwayFromP_eq_zero_of_divisible_coprime : ∀ (p : ℕ) [Fact p.Prime] (α : AfP p), (∀ n : ℕ, 0 < n → n.Coprime p → ∃ β : AfP p, IsIntAf β ∧ α = n • β) → α = 0 := by sorry
