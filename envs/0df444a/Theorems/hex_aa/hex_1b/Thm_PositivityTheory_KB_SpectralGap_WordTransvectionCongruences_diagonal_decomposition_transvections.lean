-- Prove2me | Theorems.hex_aa.hex_1b.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_diagonal_decomposition_transvections
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.diagonal_decomposition_transvections
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:00.293648+00:00
-- url     : https://prove2.me/theorems/aa1b11cf-fb5b-4585-a1e7-53e67fe57555
-- title:
--   Word Transvection Congruences: diagonal decomposition transvections
-- statement:
--   The Word Transvection Congruences construction uses the diagonal decomposition transvections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensG.lean#L7-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/PDensG.lean#L7-L46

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

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.diagonal_decomposition_transvections {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] {i j : ι} (hij : i ≠ j)
    {a : F} (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha = SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij.symm (-a⁻¹) * SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij (-1) * SpecialLinearGroup.transvection hij.symm 1 *
      SpecialLinearGroup.transvection hij (-1) := by sorry
