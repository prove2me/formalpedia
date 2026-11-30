-- Prove2me | Theorems.hex_62.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:18:41.61165+00:00
-- url     : https://prove2.me/theorems/62cb2721-1049-52c9-bb39-adad8255ab77
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Chain sheet Sum combo 574e727968cb: P2 M Ground Theory Heights  Heights Slice Cut Chain sheet Sum combo 574e727968cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Chain sheet Sum combo 574e727968cb construction uses the P2 M Ground Theory Heights  Heights Slice Cut Chain sheet Sum combo 574e727968cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L118-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutChain.lean#L118-L135

import Mathlib
import Definitions.hex_a1.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_ab.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PHessCCompPluri
import Definitions.hex_07.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLogLogCutHessDeriv
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_59.hex_aa.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsPiola
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutChain

theorem P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb {n d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {y : Fin d → ℂ} (hfin : (fibre J A y).Finite) (c₁ c₂ : ℝ)
    (F₁ F₂ F₃ F₄ F₅ : (Fin n → ℂ) → ((Fin d → ℂ) → Fin n → ℂ) → ℝ)
    (h : ∀ x ∈ fibre J A y, ∀ s, IsSheetAt J A x s →
      F₁ x s - F₂ x s = c₁ * F₃ x s + c₂ * (F₄ x s - F₅ x s)) :
    sheetSum J A F₁ y - sheetSum J A F₂ y =
      c₁ * sheetSum J A F₃ y + c₂ * (sheetSum J A F₄ y - sheetSum J A F₅ y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutChain».«sheetSum_combo» := P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb
