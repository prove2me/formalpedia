-- Prove2me | Theorems.hex_96.hex_2b.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_sl_top
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.sl_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:11.557078+00:00
-- url     : https://prove2.me/theorems/962b0d5b-6336-5d2f-9cee-aaf1f93b41ef
-- title:
--   Word Transvection Congruences: sl top
-- statement:
--   The Word Transvection Congruences construction uses the sl top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensG.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensG.lean#L48-L59

import Mathlib
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
open Matrix

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.sl_top {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field F]
    (S : Subgroup (SpecialLinearGroup ι F))
    (h : ∀ (i j : ι) (hij : i ≠ j) (c : F), SpecialLinearGroup.transvection hij c ∈ S) : S = ⊤ := by sorry
