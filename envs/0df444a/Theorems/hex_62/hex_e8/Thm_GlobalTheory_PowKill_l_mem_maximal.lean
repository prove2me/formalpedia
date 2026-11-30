-- Prove2me | Theorems.hex_62.hex_e8.Thm_GlobalTheory_PowKill_l_mem_maximal
-- name    : GlobalTheory.PowKill.l_mem_maximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:24:51.012363+00:00
-- url     : https://prove2.me/theorems/62e89c45-1b2b-5188-ae50-286faf92c8d2
-- title:
--   Pow Kill: l mem maximal
-- statement:
--   The Pow Kill construction uses the l mem maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeri.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimePowKillsFiniteLengthIntegralPowerSeri.lean#L47-L59

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_09.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.PowKill
variable {O : Type} [CommRing O] (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.PowKill.l_mem_maximal {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (I : Ideal (A O K)) (hI : I.IsMaximal) : (l : A O K) ∈ I := by sorry
