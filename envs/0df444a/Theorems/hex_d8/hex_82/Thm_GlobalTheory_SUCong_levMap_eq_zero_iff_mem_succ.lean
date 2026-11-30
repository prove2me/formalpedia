-- Prove2me | Theorems.hex_d8.hex_82.Thm_GlobalTheory_SUCong_levMap_eq_zero_iff_mem_succ
-- name    : GlobalTheory.SUCong.levMap_eq_zero_iff_mem_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:08:04.324319+00:00
-- url     : https://prove2.me/theorems/d88270e7-e2f3-557a-acc2-4afa8e891a24
-- title:
--   SUCong: lev Map eq zero iff mem succ
-- statement:
--   The SUCong construction uses the lev Map eq zero iff mem succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L40-L65

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong

theorem GlobalTheory.SUCong.levMap_eq_zero_iff_mem_succ : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → ∀ (g : GL n A), g ∈ congSU S σ H ϖ k → (levMap S ϖ k (g : Matrix n n A) = 0 ↔ g ∈ congSU S σ H ϖ (k + 1)) := by sorry
