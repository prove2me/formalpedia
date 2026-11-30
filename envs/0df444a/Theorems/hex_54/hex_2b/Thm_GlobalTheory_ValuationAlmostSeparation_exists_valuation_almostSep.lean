-- Prove2me | Theorems.hex_54.hex_2b.Thm_GlobalTheory_ValuationAlmostSeparation_exists_valuation_almostSep
-- name    : GlobalTheory.ValuationAlmostSeparation.exists_valuation_almostSep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:43:08.283286+00:00
-- url     : https://prove2.me/theorems/542b26e0-dc66-5126-bc78-ac6238e3bd6d
-- title:
--   Valuation Almost Separation: exists valuation almost Sep
-- statement:
--   The Valuation Almost Separation construction uses the exists valuation almost Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationAlmostEtaleTowerFixer.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationAlmostEtaleTowerFixer.lean#L43-L55

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixingStatement
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroupStatement
import Definitions.hex_bd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootFixedFieldCyclotomicTowerStatement
import Definitions.hex_8d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegralStatement
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationAlmostEtaleTowerFixer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory.ValuationAlmostSeparation

theorem GlobalTheory.ValuationAlmostSeparation.exists_valuation_almostSep : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], p ≠ 2 → IsClo p Ω → ∀ (T : Tower p Ω), ∃ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ IsInt p x) ∧ (∀ (g : Gal p Ω) (x : Ω), v (g x) = v x) ∧ 0 < v (p : Ω) ∧ v (p : Ω) < 1 ∧ ∀ S : Finset Ω, ∃ U : Subgroup ↥(⨅ n, Gn T n), U.Normal ∧ U.FiniteIndex ∧ (∀ s ∈ S, s ∈ Fix Ω U) ∧ AlmostSep v U := by sorry
