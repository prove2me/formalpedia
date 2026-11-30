-- Prove2me | Theorems.hex_87.hex_49.Thm_GlobalTheory_AlmostEt_kummer_moves
-- name    : GlobalTheory.AlmostEt.kummer_moves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:04:32.384131+00:00
-- url     : https://prove2.me/theorems/8749b537-8193-5248-a12a-f8088550e0a0
-- title:
--   Almost Et: kummer moves
-- statement:
--   The Almost Et construction uses the kummer moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerAutomorphismMovesIntegersAlmostUnit.lean#L12-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerAutomorphismMovesIntegersAlmostUnit.lean#L12-L57

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadiusStatement
import Definitions.hex_f0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShellStatement
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrimeStatement
import Definitions.hex_2b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.kummer_moves : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime →
    ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 →
    ∀ (G : Type) [Group G] [MulSemiringAction G L] (σ : G), (∀ x ∈ F, σ • x = x) →
    ∀ ζ α : L, IsPrimitiveRoot ζ p → α ≠ 0 → α ^ p ∈ F → σ • α = ζ * α → Moves v ⊤ σ := by sorry
