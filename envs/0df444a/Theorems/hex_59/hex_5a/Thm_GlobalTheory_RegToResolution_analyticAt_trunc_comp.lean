-- Prove2me | Theorems.hex_59.hex_5a.Thm_GlobalTheory_RegToResolution_analyticAt_trunc_comp
-- name    : GlobalTheory.RegToResolution.analyticAt_trunc_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:51.453684+00:00
-- url     : https://prove2.me/theorems/595a61dc-22bd-426b-a11d-15fbcb65aba0
-- title:
--   Reg To Resolution: analytic At trunc comp
-- statement:
--   The Reg To Resolution construction uses the analytic At trunc comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L47-L62

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RegToResolution
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.TruncCoord
open scoped ENNReal
noncomputable section

theorem GlobalTheory.RegToResolution.analyticAt_trunc_comp {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (Z : Set X) (ψ : OpenPartialHomeomorph X (Fin d → ℂ))
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (j : Fin B.n) (w : Fin n → ℂ)
    (hψ : IsStraightening A Z n ψ) (hw : w ∈ (B.chart j).target)
    (hwψ : μ ((B.chart j).symm w) ∈ ψ.source) :
    AnalyticAt ℂ (fun w' => truncCoord n d (ψ (μ ((B.chart j).symm w')))) w := by sorry
