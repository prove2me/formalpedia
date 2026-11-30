-- Prove2me | Theorems.hex_78.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_cellMon_chartQ_d85b85e2ce0d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_cellMon_chartQ_d85b85e2ce0d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:21.245399+00:00
-- url     : https://prove2.me/theorems/78a7ae7f-cb6b-57ae-8a03-3742a8e32759
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem cell Mon chart Q d85b85e2ce0d: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem cell Mon chart Q d85b85e2ce
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem cell Mon chart Q d85b85e2ce0d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech mem cell Mon chart Q d85b85e2ce0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L35-L51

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_cellMon_chartQ_d85b85e2ce0d {c : ∀ k, ι k} {t : MRingOver ℚ ι} (ht : t ∈ KH.cellMon ℚ (chartCell c).1) :
    ∃ e : K → ℕ, t = cmq c e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«mem_cellMon_chartQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_mem_cellMon_chartQ_d85b85e2ce0d
