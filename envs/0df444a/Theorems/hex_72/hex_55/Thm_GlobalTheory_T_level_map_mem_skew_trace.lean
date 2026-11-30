-- Prove2me | Theorems.hex_72.hex_55.Thm_GlobalTheory_T_level_map_mem_skew_trace
-- name    : GlobalTheory.T.level_map_mem_skew_trace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:16:57.972654+00:00
-- url     : https://prove2.me/theorems/72556ea0-94c9-5d79-9670-f39a62714caf
-- title:
--   T: level map mem skew trace
-- statement:
--   The T construction uses the level map mem skew trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTraceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapMemSkewTraceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_9a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_map_mem_skew_trace : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → 1 ≤ k → ∀ (g : GL n A), g ∈ congSU S σ H ϖ k → levMap S ϖ k (g : Matrix n n A) ∈ skewTr S σ H ϖ := by sorry
