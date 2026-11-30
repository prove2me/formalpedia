-- Prove2me | Theorems.hex_c1.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cmq_add_4c3042ad9494
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cmq_add_4c3042ad9494
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:37.077113+00:00
-- url     : https://prove2.me/theorems/c18fd038-c1cd-5524-931b-5cd0bc22e55d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cmq add 4c3042ad9494: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cmq add 4c3042ad9494
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cmq add 4c3042ad9494 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cmq add 4c3042ad9494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L27-L28

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cmq_add_4c3042ad9494 (c : ∀ k, ι k) (e f : K → ℕ) : cmq c (e + f) = cmq c e * cmq c f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«cmq_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cmq_add_4c3042ad9494
