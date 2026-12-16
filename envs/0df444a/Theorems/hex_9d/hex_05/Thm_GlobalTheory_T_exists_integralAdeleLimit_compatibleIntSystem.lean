-- Prove2me | Theorems.hex_9d.hex_05.Thm_GlobalTheory_T_exists_integralAdeleLimit_compatibleIntSystem
-- name    : GlobalTheory.T.exists_integralAdeleLimit_compatibleIntSystem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:14:21.732223+00:00
-- url     : https://prove2.me/theorems/9d05e6a3-a1f2-5a03-b7f1-8e07c80613ac
-- title:
--   T: exists integral Adele Limit compatible Int System
-- statement:
--   The T construction uses the exists integral Adele Limit compatible Int System property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdeleLimitCompatibleIntSystemStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdeleLimitCompatibleIntSystemStatement.lean#L12-L13

import Mathlib
import Definitions.hex_72.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdeleLimitCompatibleIntSystem
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_d0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdeleLimitCompatibleIntSystemStatement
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

theorem GlobalTheory.T.exists_integralAdeleLimit_compatibleIntSystem : ∀ (p : ℕ) [Fact p.Prime] (a : ℕ → ℤ), (∀ n m : ℕ, 0 < n → 0 < m → (n * m).Coprime p → (n : ℤ) ∣ a (n * m) - a n) → ∃ α : AfP p, IsIntAf α ∧ ∀ n : ℕ, 0 < n → n.Coprime p → ∃ β : AfP p, IsIntAf β ∧ α = (a n : AfP p) + n • β := by sorry
