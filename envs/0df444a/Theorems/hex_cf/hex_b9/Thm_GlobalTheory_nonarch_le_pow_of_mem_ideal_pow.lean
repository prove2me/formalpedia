-- Prove2me | Theorems.hex_cf.hex_b9.Thm_GlobalTheory_nonarch_le_pow_of_mem_ideal_pow
-- name    : GlobalTheory.nonarch_le_pow_of_mem_ideal_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:41.108501+00:00
-- url     : https://prove2.me/theorems/cfb9ade0-1668-5603-944f-a2cad5d4b078
-- title:
--   Global Theory: nonarch le pow of mem ideal pow
-- statement:
--   The Global Theory construction uses the nonarch le pow of mem ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorPowFractionalIdealNonarchSize.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsGeneratorPowFractionalIdealNonarchSize.lean#L9-L26

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_87.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorPowFractionalIdealNonarchSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory

theorem GlobalTheory.nonarch_le_pow_of_mem_ideal_pow {K : Type} [Field K] [NumberField K] (J : Ideal (𝓞 K))
    (v : K →*₀ ℝ) (h0 : ∀ x, 0 ≤ v x) (hadd : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (hint : ∀ c : 𝓞 K, v (c : K) ≤ 1) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ J, v (y : K) ≤ M) (k : ℕ) : ∀ y ∈ J ^ k, v (y : K) ≤ M ^ k := by sorry
