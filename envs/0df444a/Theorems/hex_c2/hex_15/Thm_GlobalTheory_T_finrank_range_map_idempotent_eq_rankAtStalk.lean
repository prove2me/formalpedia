-- Prove2me | Theorems.hex_c2.hex_15.Thm_GlobalTheory_T_finrank_range_map_idempotent_eq_rankAtStalk
-- name    : GlobalTheory.T.finrank_range_map_idempotent_eq_rankAtStalk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:38.281822+00:00
-- url     : https://prove2.me/theorems/c2157f25-1194-577b-ba8e-f6865972576c
-- title:
--   T: finrank range map idempotent eq rank At Stalk
-- statement:
--   The T construction uses the finrank range map idempotent eq rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalkStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeMapIdempotentEqRankAtStalkStatement.lean#L6-L10

import Mathlib
import Definitions.hex_fa.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalk
import Mathlib
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_range_map_idempotent_eq_rankAtStalk : ∀ (A : Type) [CommRing A] (n : ℕ) (P : Matrix (Fin n) (Fin n) A), P * P = P →
    ∀ (k : Type) [Field k] (g : A →+* k),
      Module.finrank k (LinearMap.range (P.map g).mulVecLin) =
        Module.rankAtStalk (LinearMap.range P.mulVecLin) (⟨RingHom.ker g, RingHom.ker_isPrime g⟩ : PrimeSpectrum A) := by sorry
