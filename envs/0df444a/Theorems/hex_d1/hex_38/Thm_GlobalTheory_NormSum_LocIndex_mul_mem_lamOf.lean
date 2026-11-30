-- Prove2me | Theorems.hex_d1.hex_38.Thm_GlobalTheory_NormSum_LocIndex_mul_mem_lamOf
-- name    : GlobalTheory.NormSum.LocIndex.mul_mem_lamOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:00:52.655263+00:00
-- url     : https://prove2.me/theorems/d138380a-cc15-58f0-8f9c-4f38d862644c
-- title:
--   Loc Index: mul mem lam Of
-- statement:
--   The Loc Index construction uses the mul mem lam Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalBasisLatticeIndexCoprime.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalBasisLatticeIndexCoprime.lean#L33-L44

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprime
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.LocIndex

theorem GlobalTheory.NormSum.LocIndex.mul_mem_lamOf (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (a : 𝓞 D.host.K) {w : ℂ}
    (hw : w ∈ lamOf D cc δ) : w * D.host.φ₀ ((a : D.host.K) : D.host.E) ∈ lamOf D cc δ := by sorry
