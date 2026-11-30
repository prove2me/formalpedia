-- Prove2me | Theorems.hex_5d.hex_5b.Thm_GlobalTheory_Lin_LogFree_sum_log_div_le
-- name    : GlobalTheory.Lin.LogFree.sum_log_div_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:39.516014+00:00
-- url     : https://prove2.me/theorems/5d5bd3e4-d752-545f-a2fd-1b61645a5996
-- title:
--   Log Free: sum log div le
-- statement:
--   The Log Free construction uses the sum log div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogFreeZeroDensityDirichletOneModulus.lean#L137-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LogFreeZeroDensityDirichletOneModulus.lean#L137-L156

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_0b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZeroFreePrincipal
import Definitions.hex_d8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogFactorialEqSumVonMangoldtMulDiv
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DirichletLFewZerosSmallDiscStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLargeVonMangoldtLogPowerSeriesNearZeroStatement
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LargeMeanOfLargeDerivativeStatement
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimeMeanValueCharactersTwistIntegralLeStatement
import Definitions.hex_3c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogFreeZeroDensityDirichletOneModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.LogFree

theorem GlobalTheory.Lin.LogFree.sum_log_div_le : ∃ CM : ℝ, 0 ≤ CM ∧ ∀ N y : ℝ, 1 ≤ y →
    ∑ p ∈ primesIoc N y, (p : ℝ) * ‖(Real.log p : ℂ) / p‖ ^ 2 / Real.log p ≤ Real.log y + CM := by sorry
