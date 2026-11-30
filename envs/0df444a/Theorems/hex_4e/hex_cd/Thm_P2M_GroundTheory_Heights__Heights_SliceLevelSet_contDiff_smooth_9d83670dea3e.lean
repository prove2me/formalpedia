-- Prove2me | Theorems.hex_4e.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:17.218398+00:00
-- url     : https://prove2.me/theorems/4ecdad7f-849e-5faf-a277-bca6137a153a
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set cont Diff smooth 9d83670dea3e: P2 M Ground Theory Heights  Heights Slice Level Set cont Diff smooth 9d83670dea3e
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set cont Diff smooth 9d83670dea3e construction uses the P2 M Ground Theory Heights  Heights Slice Level Set cont Diff smooth 9d83670dea3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L30-L32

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

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e {a : ℝ → ℝ} (ha : Continuous a) (k : ℕ) : ContDiff ℝ ∞ (smooth a k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSet».«contDiff_smooth» := P2M_GroundTheory_Heights__Heights_SliceLevelSet_contDiff_smooth_9d83670dea3e
