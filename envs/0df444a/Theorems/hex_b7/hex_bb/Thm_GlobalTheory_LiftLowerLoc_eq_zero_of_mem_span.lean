-- Prove2me | Theorems.hex_b7.hex_bb.Thm_GlobalTheory_LiftLowerLoc_eq_zero_of_mem_span
-- name    : GlobalTheory.LiftLowerLoc.eq_zero_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:23.013908+00:00
-- url     : https://prove2.me/theorems/b7bbc885-40c7-543e-b23e-bce6dfe80bb6
-- title:
--   Lift Lower Loc: eq zero of mem span
-- statement:
--   The Lift Lower Loc construction uses the eq zero of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemSpan.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfMemSpan.lean#L13-L22

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_87.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReduction
import Definitions.hex_08.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LiftLowerLoc

theorem GlobalTheory.LiftLowerLoc.eq_zero_of_mem_span {X : Type} [TopologicalSpace X] (φ : GlobalTheory.WeilM.SB X →ₗ[ℂ] ℂ) (G : Set (X → ℂ))
    (hG : ∀ g ∈ G, ∃ hg : g ∈ GlobalTheory.WeilM.SB X, φ ⟨g, hg⟩ = 0) (Ψ : GlobalTheory.WeilM.SB X)
    (hΨ : Ψ.1 ∈ Submodule.span ℂ G) : φ Ψ = 0 := by sorry
