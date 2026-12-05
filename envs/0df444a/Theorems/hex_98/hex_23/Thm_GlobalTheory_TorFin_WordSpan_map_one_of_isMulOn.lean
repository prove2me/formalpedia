-- Prove2me | Theorems.hex_98.hex_23.Thm_GlobalTheory_TorFin_WordSpan_map_one_of_isMulOn
-- name    : GlobalTheory.TorFin.WordSpan.map_one_of_isMulOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:16:23.401265+00:00
-- url     : https://prove2.me/theorems/98230e1d-b981-52e2-8af2-3dc8d5976f06
-- title:
--   Word Span: map one of is Mul On
-- statement:
--   The Word Span construction uses the map one of is Mul On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L10-L15

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFin.WordSpan.map_one_of_isMulOn {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
    (hs : IsMulOn J s) : s 1 = 1 := by sorry
