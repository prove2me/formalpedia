-- Prove2me | Theorems.hex_ba.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:37.905131+00:00
-- url     : https://prove2.me/theorems/bac39027-f771-55ab-ba4e-b7b479ece230
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell Mon aeval Q ne 2e20492a0007: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell Mon aeval Q ne 2e20492a0007
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell Mon aeval Q ne 2e20492a0007 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech cell Mon aeval Q ne 2e20492a0007 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L109-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L109-L118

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
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007 {I : ∀ k, Finset (ι k)} (hI : ∀ k, ∀ i ∈ I k, y ⟨k, i⟩ ≠ 0) :
    ∀ t ∈ KH.cellMon ℚ I, aeval y t ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«cellMon_aevalQ_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_cellMon_aevalQ_ne_2e20492a0007
