-- Prove2me | Theorems.hex_da.hex_00.Thm_GlobalTheory_IdemRankStalk_finrank_range_map_eq_rankAtStalk
-- name    : GlobalTheory.IdemRankStalk.finrank_range_map_eq_rankAtStalk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:44.237837+00:00
-- url     : https://prove2.me/theorems/da00db83-f04d-4ab8-9a55-cf435545e9c4
-- title:
--   Idem Rank Stalk: finrank range map eq rank At Stalk
-- statement:
--   The Idem Rank Stalk construction uses the finrank range map eq rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalk.lean#L35-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalk.lean#L35-L85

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

theorem GlobalTheory.IdemRankStalk.finrank_range_map_eq_rankAtStalk (A : Type) [CommRing A] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) A) (hP : P * P = P) (k : Type) [Field k] (g : A →+* k) :
    Module.finrank k (LinearMap.range (P.map g).mulVecLin) =
      Module.rankAtStalk (LinearMap.range P.mulVecLin)
        (⟨RingHom.ker g, RingHom.ker_isPrime g⟩ : PrimeSpectrum A) := by sorry
