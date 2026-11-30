-- Prove2me | Theorems.hex_d7.hex_91.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_mem_parahoricTimesPrincipalCongruence_iff
-- name    : PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.mem_parahoricTimesPrincipalCongruence_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:13:10.187126+00:00
-- url     : https://prove2.me/theorems/d7919424-d4ab-50ec-8773-c16da9a935e1
-- title:
--   Word Transvection Congruences: mem parahoric Times Principal Congruence iff
-- statement:
--   The Word Transvection Congruences construction uses the mem parahoric Times Principal Congruence iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L46-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L46-L66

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

theorem PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.mem_parahoricTimesPrincipalCongruence_iff (π : 𝓞 L) (hπ : (π : L) ≠ 0) {i j : Fin N} (h : i ≠ j) (hi : (i : ℕ) = 0) (t : 𝓞 L) :
    SpecialLinearGroup.transvection h ((t : L) / π) ∈ Kg L N π 1 := by sorry
