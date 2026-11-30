-- Prove2me | Theorems.hex_c6.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_movM_apply
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.movM_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:51.177128+00:00
-- url     : https://prove2.me/theorems/c657fa8e-f857-5250-bf7b-d78a086c5c4a
-- title:
--   Gr Chart: mov M apply
-- statement:
--   The Gr Chart construction uses the mov M apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L99-L102

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.movM_apply (R : Finset (Fin N)) {e : Fin m → Fin N} (he : Function.Injective e)
    (ε : Fin N → Fin m → ℂ) (u : Finset (Fin N) → ℂ) {r : Fin N} (hr : r ∈ R) (s : Fin m) :
    movM R e ε u r (e s) = ε r s * u (rowsOf e r s) := by sorry
