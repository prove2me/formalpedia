-- Prove2me | Theorems.hex_61.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:17.20801+00:00
-- url     : https://prove2.me/theorems/61b62ea3-0559-5128-a7f2-20d3098955cf
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set fatou c6c64141e3ec: P2 M Ground Theory Heights  Heights Slice Level Set fatou c6c64141e3ec
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set fatou c6c64141e3ec construction uses the P2 M Ground Theory Heights  Heights Slice Level Set fatou c6c64141e3ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L66-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSet.lean#L66-L107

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

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec {n d : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    (hfin : ∀ y, (fibre I A y).Finite)
    (K : (Fin n → ℂ) → ((Fin d → ℂ) → Fin n → ℂ) → (Fin d → ℂ) → ℝ) (T : (Fin n → ℂ) → ℝ)
    (w : ℕ → ℝ → ℝ) (a : ℝ → ℝ) (hw : ∀ r, Tendsto (fun k => w k r) atTop (𝓝 (a r))) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ k, Integrable (fun y => sheetSum I A (fun x s => |w k (T x) * K x s y|) y))
    (hle : ∀ k, (∫ y, sheetSum I A (fun x s => |w k (T x) * K x s y|) y) ≤ C) :
    Integrable (fun y => sheetSum I A (fun x s => |a (T x) * K x s y|) y) ∧
      (∫ y, sheetSum I A (fun x s => |a (T x) * K x s y|) y) ≤ C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSet».«fatou» := P2M_GroundTheory_Heights__Heights_SliceLevelSet_fatou_c6c64141e3ec
