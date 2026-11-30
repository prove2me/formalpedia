-- Prove2me | Theorems.hex_5f.hex_a9.Thm_GlobalTheory_NormSum_Minor_prod_prod_sum
-- name    : GlobalTheory.NormSum.Minor.prod_prod_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:25:02.557764+00:00
-- url     : https://prove2.me/theorems/5fa9b65f-25d2-55b0-b84e-f3bc7133ee3a
-- title:
--   Minor: prod prod sum
-- statement:
--   The Minor construction uses the prod prod sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L75-L78

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix

theorem GlobalTheory.NormSum.Minor.prod_prod_sum {R T S : Type*} [CommSemiring R] [Fintype T] [DecidableEq T] [Fintype S] (n : T → ℕ)
    (f : ∀ τ, Fin (n τ) → S → R) :
    ∏ τ, ∏ j, ∑ s, f τ j s = ∑ t : ∀ τ, Fin (n τ) → S, ∏ τ, ∏ j, f τ j (t τ j) := by sorry
