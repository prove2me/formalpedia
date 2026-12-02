-- Prove2me | Theorems.hex_c7.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Chart_mul_sgUInv
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.mul_sgUInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:33:02.779055+00:00
-- url     : https://prove2.me/theorems/c7182b99-969c-50a7-ba7d-aa8bae477dd2
-- title:
--   Chart: mul sg UInv
-- statement:
--   The Chart construction uses the mul sg UInv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameBallCoordinate.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameBallCoordinate.lean#L31-L33

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_e0.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PPartRealSmul
import Definitions.hex_75.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInversePropertiesStatement
import Definitions.hex_48.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameBallCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart
variable {j j' : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Chart.mul_sgUInv {u : Matrix (Sg j j') (Sg j j') ℂ} (hu : IsSgU u) :
    u * (sgI j j' * uᴴ * sgI j j') = 1 := by sorry
