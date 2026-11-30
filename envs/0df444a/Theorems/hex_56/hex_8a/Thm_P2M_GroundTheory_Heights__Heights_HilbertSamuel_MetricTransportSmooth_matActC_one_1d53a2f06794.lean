-- Prove2me | Theorems.hex_56.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:18:38.486887+00:00
-- url     : https://prove2.me/theorems/568a1e19-3440-5cee-9802-6de6a6d95b07
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Transport Smooth mat Act C one 1d53a2f06794: P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Transport Smooth mat Act C one 1d53a2f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Transport Smooth mat Act C one 1d53a2f06794 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Metric Transport Smooth mat Act C one 1d53a2f06794 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricTransportSmooth.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMetricTransportSmooth.lean#L15-L17

import Mathlib
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_53.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricTransportSmooth
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_e1.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricTransportSmooth
import Theorems.hex_cb.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_matActC_one_cf3e2a16ed17

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ChangeOfLattice
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MetricTransportSmooth

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794 {J : Type} [Fintype J] [DecidableEq J] (z : J → ℂ) : matActC (1 : Matrix J J ℚ) z = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MetricTransportSmooth».«matActC_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MetricTransportSmooth_matActC_one_1d53a2f06794
