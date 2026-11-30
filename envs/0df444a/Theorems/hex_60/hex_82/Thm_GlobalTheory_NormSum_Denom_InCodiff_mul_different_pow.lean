-- Prove2me | Theorems.hex_60.hex_82.Thm_GlobalTheory_NormSum_Denom_InCodiff_mul_different_pow
-- name    : GlobalTheory.NormSum.Denom.InCodiff.mul_different_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:06.759243+00:00
-- url     : https://prove2.me/theorems/6082076c-f00d-5c8c-b543-dd68258c06fe
-- title:
--   In Codiff: mul different pow
-- statement:
--   The In Codiff construction uses the mul different pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationDenominatorsAndHostFieldSizes.lean#L54-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationDenominatorsAndHostFieldSizes.lean#L54-L67

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Denom
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.NormSum.Denom.InCodiff.mul_different_pow {x : E} (hx : InCodiff x) (h : ℕ) :
    ∀ a ∈ differentIdeal ℤ (𝓞 E) ^ h, IsIntegral ℤ ((a : E) * x ^ h) := by sorry
