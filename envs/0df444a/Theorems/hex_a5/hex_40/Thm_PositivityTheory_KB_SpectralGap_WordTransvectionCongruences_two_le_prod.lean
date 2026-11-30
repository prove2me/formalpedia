-- Prove2me | Theorems.hex_a5.hex_40.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_two_le_prod
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.two_le_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:58.354097+00:00
-- url     : https://prove2.me/theorems/a5406bb0-4d78-4a58-bc35-5a90cc22fe93
-- title:
--   Word Transvection Congruences: two le prod
-- statement:
--   The Word Transvection Congruences construction uses the two le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensM.lean#L7-L24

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

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.two_le_prod {L : Type*} [Field L] [NumberField L] (π : 𝓞 L) (hπ : ¬ IsUnit π) (h0 : π ≠ 0) :
    (2 : ℝ) ≤ ∏ w : InfinitePlace L, w (π : L) ^ w.mult := by sorry
