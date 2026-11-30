-- Prove2me | Theorems.hex_98.hex_47.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_smooth_nonneg_3e807b67e7d4
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSet_smooth_nonneg_3e807b67e7d4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:01.150834+00:00
-- url     : https://prove2.me/theorems/9847b4aa-6365-5480-98f2-beb6d5469011
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set smooth nonneg 3e807b67e7d4: P2 M Ground Theory Heights  Heights Slice Level Set smooth nonneg 3e807b67e7d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set smooth nonneg 3e807b67e7d4 construction uses the P2 M Ground Theory Heights  Heights Slice Level Set smooth nonneg 3e807b67e7d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L38-L43

import Mathlib
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_ea.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSet

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSet_smooth_nonneg_3e807b67e7d4 {a : ℝ → ℝ} (ha0 : ∀ r, 0 ≤ a r) (k : ℕ) (r : ℝ) : 0 ≤ smooth a k r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSet».«smooth_nonneg» := P2M_GroundTheory_Heights__Heights_SliceLevelSet_smooth_nonneg_3e807b67e7d4
