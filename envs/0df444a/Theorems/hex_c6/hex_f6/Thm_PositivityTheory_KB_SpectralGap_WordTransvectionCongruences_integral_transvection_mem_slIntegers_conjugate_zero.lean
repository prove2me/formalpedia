-- Prove2me | Theorems.hex_c6.hex_f6.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_integral_transvection_mem_slIntegers_conjugate_zero
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.integral_transvection_mem_slIntegers_conjugate_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:13:08.864777+00:00
-- url     : https://prove2.me/theorems/c6f66c19-4106-5a9d-b335-565d2eece329
-- title:
--   Word Transvection Congruences: integral transvection mem sl Integers conjugate zero
-- statement:
--   The Word Transvection Congruences construction uses the integral transvection mem sl Integers conjugate zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L36-L44

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.integral_transvection_mem_slIntegers_conjugate_zero (π : 𝓞 L) {i j : Fin N} (h : i ≠ j) (t : 𝓞 L) :
    SpecialLinearGroup.transvection h (t : L) ∈ Kg L N π 0 := by sorry
