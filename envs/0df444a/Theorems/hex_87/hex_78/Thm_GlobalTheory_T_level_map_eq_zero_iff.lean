-- Prove2me | Theorems.hex_87.hex_78.Thm_GlobalTheory_T_level_map_eq_zero_iff
-- name    : GlobalTheory.T.level_map_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:16:56.299189+00:00
-- url     : https://prove2.me/theorems/8778fde7-5fc5-50d4-946a-e285cc84cf9f
-- title:
--   T: level map eq zero iff
-- statement:
--   The T construction uses the level map eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIffStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIffStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIffStatement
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

theorem GlobalTheory.T.level_map_eq_zero_iff : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → ∀ (g : GL n A), g ∈ congSU S σ H ϖ k → (levMap S ϖ k (g : Matrix n n A) = 0 ↔ g ∈ congSU S σ H ϖ (k + 1)) := by sorry
