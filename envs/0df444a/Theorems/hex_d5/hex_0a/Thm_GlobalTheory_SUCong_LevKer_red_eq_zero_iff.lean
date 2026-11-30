-- Prove2me | Theorems.hex_d5.hex_0a.Thm_GlobalTheory_SUCong_LevKer_red_eq_zero_iff
-- name    : GlobalTheory.SUCong.LevKer.red_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:08:04.314328+00:00
-- url     : https://prove2.me/theorems/d50acb20-e64e-55e5-92cf-ca7ac2deb59d
-- title:
--   Lev Ker: red eq zero iff
-- statement:
--   The Lev Ker construction uses the red eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L31-L34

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
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.LevKer
variable {A : Type} [CommRing A]

theorem GlobalTheory.SUCong.LevKer.red_eq_zero_iff (S : Subring A) (ϖ : A) (hϖ : ϖ ∈ S) (s : A) (hs : s ∈ S) :
    red S ϖ s = 0 ↔ ∃ t ∈ S, s = ϖ * t := by sorry
