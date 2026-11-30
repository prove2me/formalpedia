-- Prove2me | Theorems.hex_d2.hex_d5.Thm_GlobalTheory_SUCong_LevKer_mem_piIdeal_iff
-- name    : GlobalTheory.SUCong.LevKer.mem_piIdeal_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:04.469002+00:00
-- url     : https://prove2.me/theorems/d2d51fc3-4cb0-5817-be66-674c0049ffd0
-- title:
--   Lev Ker: mem pi Ideal iff
-- statement:
--   The Lev Ker construction uses the mem pi Ideal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelMapEqZeroIff.lean#L19-L29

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

theorem GlobalTheory.SUCong.LevKer.mem_piIdeal_iff (S : Subring A) (ϖ : A) (hϖ : ϖ ∈ S) (s : S) :
    s ∈ piIdeal S ϖ ↔ ∃ t ∈ S, (s : A) = ϖ * t := by sorry
