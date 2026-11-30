-- Prove2me | Theorems.hex_9e.hex_0b.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_exists_small
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.exists_small
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:07.604057+00:00
-- url     : https://prove2.me/theorems/9e0b5d65-1afc-4fb5-994d-a6fd0ff33886
-- title:
--   Word Transvection Congruences: exists small
-- statement:
--   The Word Transvection Congruences construction uses the exists small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L26-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L26-L57

import Mathlib
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.exists_small {L : Type*} [Field L] [NumberField L] (π : 𝓞 L) (hπ : ¬ IsUnit π) (h0 : π ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : 𝓞 L, y ≠ 0 ∧ ∃ k : ℕ, ∀ w : InfinitePlace L, w ((y : L) / (π : L) ^ k) < ε := by sorry
