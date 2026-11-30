-- Prove2me | Theorems.hex_85.hex_b3.Thm_GlobalTheory_IdemRankStalk_finrank_range_baseChange_eq
-- name    : GlobalTheory.IdemRankStalk.finrank_range_baseChange_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:30.453613+00:00
-- url     : https://prove2.me/theorems/85b3e39f-eb66-5d90-937a-4c1b890b9466
-- title:
--   Idem Rank Stalk: finrank range base Change eq
-- statement:
--   The Idem Rank Stalk construction uses the finrank range base Change eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalk.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalk.lean#L10-L33

import Mathlib
import Definitions.hex_fa.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IdemRankStalk

theorem GlobalTheory.IdemRankStalk.finrank_range_baseChange_eq {R S M : Type} [CommRing R] [Field S] [Algebra R S]
    [AddCommGroup M] [Module R M] (e : M →ₗ[R] M) (he : e ∘ₗ e = e) :
    Module.finrank S (LinearMap.range (e.baseChange S)) =
      Module.finrank S (S ⊗[R] LinearMap.range e) := by sorry
