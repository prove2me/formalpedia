-- Prove2me | Theorems.hex_9f.hex_2b.Thm_GlobalTheory_T_null_set_image_under_holoMap
-- name    : GlobalTheory.T.null_set_image_under_holoMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:25:32.754995+00:00
-- url     : https://prove2.me/theorems/9f2b4082-c41a-5ce1-a38f-e6a6d09ff55b
-- title:
--   T: null set image under holo Map
-- statement:
--   The T construction uses the null set image under holo Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NullSetImageUnderHoloMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NullSetImageUnderHoloMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bc.hex_10.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMap
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_6d.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NullSetImageUnderHoloMapStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.null_set_image_under_holoMap : ∀ (e : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X) (B : FinHolAtlas e Y) (h : Y → X) (Z : Set Y), HoloMap B A h → IsNull B Z → IsNull A (h '' Z) := by sorry
