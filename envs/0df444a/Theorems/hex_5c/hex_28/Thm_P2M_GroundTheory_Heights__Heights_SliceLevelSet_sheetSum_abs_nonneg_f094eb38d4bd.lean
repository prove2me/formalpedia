-- Prove2me | Theorems.hex_5c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:19:18.234617+00:00
-- url     : https://prove2.me/theorems/5c288c05-ee6b-5a55-b4ea-7732dd7c6ac2
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set sheet Sum abs nonneg f094eb38d4bd: P2 M Ground Theory Heights  Heights Slice Level Set sheet Sum abs nonneg f094eb38d4bd
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set sheet Sum abs nonneg f094eb38d4bd construction uses the P2 M Ground Theory Heights  Heights Slice Level Set sheet Sum abs nonneg f094eb38d4bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L57-L64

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

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd {n d : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (F : (Fin n → ℂ) → ((Fin d → ℂ) → Fin n → ℂ) → ℝ) (y : Fin d → ℂ) :
    0 ≤ sheetSum I A (fun x s => |F x s|) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSet».«sheetSum_abs_nonneg» := P2M_GroundTheory_Heights__Heights_SliceLevelSet_sheetSum_abs_nonneg_f094eb38d4bd
