-- Prove2me | Theorems.hex_be.hex_4a.Thm_PositivityTheory_KB_SpectralGap_PGap_t_trick
-- name    : PositivityTheory.KB.SpectralGap.PGap.t_trick
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:11:40.480382+00:00
-- url     : https://prove2.me/theorems/be4a5fde-e33b-58cc-8bf8-b86aea062d9c
-- title:
--   PGap: t trick
-- statement:
--   The PGap construction uses the t trick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/AeEqCosetAvgOfMemInvariantSubspace.lean#L34-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/AeEqCosetAvgOfMemInvariantSubspace.lean#L34-L65

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap

theorem PositivityTheory.KB.SpectralGap.PGap.t_trick {I X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h : ∀ t : ℝ, 0 < t → |I| ≤ (t * X + Y / t) / 10) :
    |I| ≤ 1 / 5 * (Real.sqrt X * Real.sqrt Y) := by sorry
