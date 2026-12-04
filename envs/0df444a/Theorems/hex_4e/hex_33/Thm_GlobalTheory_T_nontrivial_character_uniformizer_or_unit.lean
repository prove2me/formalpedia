-- Prove2me | Theorems.hex_4e.hex_33.Thm_GlobalTheory_T_nontrivial_character_uniformizer_or_unit
-- name    : GlobalTheory.T.nontrivial_character_uniformizer_or_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:47.501226+00:00
-- url     : https://prove2.me/theorems/4e330263-12c7-5c2c-a33f-01ff6be1bac1
-- title:
--   T: nontrivial character uniformizer or unit
-- statement:
--   The T construction uses the nontrivial character uniformizer or unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NontrivialCharacterUniformizerOrUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.nontrivial_character_uniformizer_or_unit : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ν : kˣ →* ℂˣ) (ϖ : kˣ), IsUnif ϖ → ν ≠ 1 → ν ϖ ≠ 1 ∨ ∃ u : kˣ, valuation k (u : k) = 1 ∧ ν u ≠ 1 := by sorry
