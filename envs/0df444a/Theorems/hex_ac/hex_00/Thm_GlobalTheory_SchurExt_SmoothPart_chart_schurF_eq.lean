-- Prove2me | Theorems.hex_ac.hex_00.Thm_GlobalTheory_SchurExt_SmoothPart_chart_schurF_eq
-- name    : GlobalTheory.SchurExt.SmoothPart.chart_schurF_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:00.875263+00:00
-- url     : https://prove2.me/theorems/ac00d04a-56b5-5a45-ace1-0c07e8d6b123
-- title:
--   Smooth Part: chart schur F eq
-- statement:
--   The Smooth Part construction uses the chart schur F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L149-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L149-L209

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {m r : ℕ}

theorem GlobalTheory.SchurExt.SmoothPart.chart_schurF_eq (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ)
    (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ)
    (g : GA E (m + r + 1 + 1)) (x : Lie E (m + r + 1 + 1)) (hx : IsUnit (Matrix.of x))
    (hD : IsUnit (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x)).det)
    (hDf : IsUnit (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E))).det) :
    chart (schurF β b₁ χ) g x =
      GlobalTheory.WhitBump.psiInf (Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) (Fin.last m) 0) *
      GlobalTheory.WhitBump.psiFin (Xof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) (Fin.last m) 0) *
      chart β (finGL E _ (mkGL (Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)))))
        (toL (Scof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x))) *
      chart b₁ (finGL E _ (mkGL (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)))))
        (toL (Dof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x))) *
      ((χ (fun i j => Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pInf E) * Matrix.of x) i j) : ℂ) *
        (open Classical in if ∀ i j, Yof ((g : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) (Ad E)).map (pFin E)) i j ∈
          GroundTheory.Global.integralFiniteAdeles (𝓞 E) E then 1 else 0)) := by sorry
