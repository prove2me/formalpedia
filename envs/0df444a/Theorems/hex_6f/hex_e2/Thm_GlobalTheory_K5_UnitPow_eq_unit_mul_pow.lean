-- Prove2me | Theorems.hex_6f.hex_e2.Thm_GlobalTheory_K5_UnitPow_eq_unit_mul_pow
-- name    : GlobalTheory.K5.UnitPow.eq_unit_mul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:39:02.464163+00:00
-- url     : https://prove2.me/theorems/6fe23b5a-fe57-51f1-96dc-7c36666fdaf7
-- title:
--   Unit Pow: eq unit mul pow
-- statement:
--   The Unit Pow construction uses the eq unit mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqUnitMulPowCyclotomicUniformizer.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqUnitMulPowCyclotomicUniformizer.lean#L11-L21

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_61.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOfMemAdjoinStatement
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevelStatement
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqUnitMulPowCyclotomicUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.UnitPow

theorem GlobalTheory.K5.UnitPow.eq_unit_mul_pow : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω), ∀ b ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), b ≠ 0 → ∃ (n k : ℕ), 1 ≤ n ∧ ∃ u ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), ∃ u' ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), u * u' = 1 ∧ b = u * (T.ζ n - 1) ^ k := by sorry
