-- Prove2me | Theorems.hex_49.hex_94.Thm_GlobalTheory_EisensteinCongruence_mem_of_mul_mem
-- name    : GlobalTheory.EisensteinCongruence.mem_of_mul_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:31:23.528442+00:00
-- url     : https://prove2.me/theorems/4994030a-784c-513c-a865-8980e2ec0204
-- title:
--   Eisenstein Congruence: mem of mul mem
-- statement:
--   The Eisenstein Congruence construction uses the mem of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L186-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/WeierstrassPComplexMultiplicationCongruenceModPr.lean#L186-L206

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.EisensteinCongruence

theorem GlobalTheory.EisensteinCongruence.mem_of_mul_mem (L : PeriodPair) {α : ℂ} {p m : ℕ} (h0 : α ≠ 0)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hp : ‖α‖ ^ 2 = p) (hc : p.Coprime m) {t : ℂ}
    (hm : (m : ℂ) * t ∈ L.lattice) (ht : α * t ∈ L.lattice) : t ∈ L.lattice := by sorry
