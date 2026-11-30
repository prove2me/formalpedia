-- Prove2me | Theorems.hex_d4.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_ChartCount_sum_range_eq_choose
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.ChartCount.sum_range_eq_choose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:07:18.21212+00:00
-- url     : https://prove2.me/theorems/d42f8aa6-fd4c-5d8c-a3b2-839d104a26fc
-- title:
--   Chart Count: sum range eq choose
-- statement:
--   The Chart Count construction uses the sum range eq choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagDimensionIndexEquiv.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagDimensionIndexEquiv.lean#L9-L10

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_9b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDimensionIndexEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.ChartCount

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.ChartCount.sum_range_eq_choose (m : ℕ) : ∑ i ∈ Finset.range m, i = m.choose 2 := by sorry
