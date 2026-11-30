-- Prove2me | Theorems.hex_cb.hex_50.Thm_GlobalTheory_CharDotKill_charDot_kill
-- name    : GlobalTheory.CharDotKill.charDot_kill
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T11:07:49.693923+00:00
-- url     : https://prove2.me/theorems/cb50ed95-5171-4041-81d9-2c9f97c3fa9f
-- title:
--   Char Dot Kill: char Dot kill
-- statement:
--   The Char Dot Kill construction uses the char Dot kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupAddCharDotProductTrivialOnCompact.lean#L39-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupAddCharDotProductTrivialOnCompact.lean#L39-L66

import Mathlib
import Definitions.hex_7a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsAlt
import Definitions.hex_1a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupAddCharDotProductTrivialOnCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CharDotKill

theorem GlobalTheory.CharDotKill.charDot_kill : ∀ {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [NonarchimedeanAddGroup K] (χ : AddChar K ℂ), Continuous χ → ∀ (κ : Type) [Fintype κ]
    (C : Set (κ → K)), IsCompact C → ∃ H : OpenAddSubgroup (κ → K),
      ∀ z ∈ C, ∀ a ∈ H, ∀ b ∈ H, χ (z ⬝ᵥ b + a ⬝ᵥ b) = 1 := by sorry
