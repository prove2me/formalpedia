-- Prove2me | Theorems.hex_d6.hex_ea.Thm_GlobalTheory_RatPointSum_norm_mixedEmbedding_le_sum
-- name    : GlobalTheory.RatPointSum.norm_mixedEmbedding_le_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:31:04.804287+00:00
-- url     : https://prove2.me/theorems/d6eaa260-6390-5af3-9580-cfca53ef5b29
-- title:
--   Rat Point Sum: norm mixed Embedding le sum
-- statement:
--   The Rat Point Sum construction uses the norm mixed Embedding le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormMixedEmbeddingNatMulLe.lean#L14-L19

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSummableMajorantAdelicSchwartzLocallyUnifo
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.RatPointSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatPointSum.norm_mixedEmbedding_le_sum (x : F) : ‖mixedEmbedding F x‖ ≤ ∑ w : InfinitePlace F, w x := by sorry
