-- Prove2me | Theorems.hex_b4.hex_69.Thm_GlobalTheory_HtDiff_abs_finsum_sub_le
-- name    : GlobalTheory.HtDiff.abs_finsum_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:17.797325+00:00
-- url     : https://prove2.me/theorems/b469a0a4-6882-5cde-a765-a073816b8840
-- title:
--   Ht Diff: abs finsum sub le
-- statement:
--   The Ht Diff construction uses the abs finsum sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L7-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L7-L32

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.HtDiff

theorem GlobalTheory.HtDiff.abs_finsum_sub_le {V : Type} (f₁ f₂ b : V → ℝ) (S : Finset V) (c : ℝ)
    (hS : ∀ v ∉ S, f₁ v = f₂ v) (hb : ∀ v, |f₁ v - f₂ v| ≤ c * b v) :
    |∑ᶠ v, f₁ v - ∑ᶠ v, f₂ v| ≤ max 0 (c * ∑ v ∈ S, b v) := by sorry
