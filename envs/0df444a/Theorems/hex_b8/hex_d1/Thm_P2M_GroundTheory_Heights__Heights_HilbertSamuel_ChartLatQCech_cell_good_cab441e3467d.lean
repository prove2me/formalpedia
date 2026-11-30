-- Prove2me | Theorems.hex_b8.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:37.165961+00:00
-- url     : https://prove2.me/theorems/b8d1b3e2-03de-5f63-8045-069eb3bc098d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell good cab441e3467d: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell good cab441e3467d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell good cab441e3467d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell good cab441e3467d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L545-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L545-L551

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} (J : KH.Cell K ι 0)
    (hJ : ∀ k, y ⟨k, cellChart J k⟩ ≠ 0) : ∀ k, ∀ i ∈ J.1 k, y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«cell_good» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cell_good_cab441e3467d
