-- Prove2me | Theorems.hex_9c.hex_b8.Thm_GlobalTheory_Harm_sum_smul_mem_of_sum_zpow_smul_mem_on
-- name    : GlobalTheory.Harm.sum_smul_mem_of_sum_zpow_smul_mem_on
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:47.278772+00:00
-- url     : https://prove2.me/theorems/9cb8d9b8-e230-4276-84f3-caadb9a900bd
-- title:
--   Harm: sum smul mem of sum zpow smul mem on
-- statement:
--   The Harm construction uses the sum smul mem of sum zpow smul mem on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L219-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L219-L237

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.Harm.sum_smul_mem_of_sum_zpow_smul_mem_on (W : Submodule K V) {U : Set K} (hU : U.Infinite)
    (hU0 : ∀ u ∈ U, u ≠ 0) (S : Finset ι) (e : ι → ℤ) (v : ι → V)
    (h : ∀ u ∈ U, ∑ i ∈ S, u ^ e i • v i ∈ W) (f : ℤ → K) :
    ∑ i ∈ S, f (e i) • v i ∈ W := by sorry
