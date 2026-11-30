-- Prove2me | Theorems.hex_be.hex_1b.Thm_PositivityTheory_KB_SpectralGap_dens_holds
-- name    : PositivityTheory.KB.SpectralGap.dens_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:13:10.525134+00:00
-- url     : https://prove2.me/theorems/be1b9cd5-1e64-5d90-94f4-739d43657b4c
-- title:
--   Spectral Gap: dens holds
-- statement:
--   The Spectral Gap construction uses the dens holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L167-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L167-L204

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
open WordTransvectionCongruences

theorem PositivityTheory.KB.SpectralGap.dens_holds : Dens := by sorry
