-- Prove2me | Theorems.hex_c4.hex_10.Thm_GlobalTheory_CxForm_HolAtlas_ofReal_posNeg
-- name    : GlobalTheory.CxForm.HolAtlas.ofReal_posNeg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:23:09.839618+00:00
-- url     : https://prove2.me/theorems/c410133f-cc93-54dd-aff5-3549ad16a765
-- title:
--   Hol Atlas: of Real pos Neg
-- statement:
--   The Hol Atlas construction uses the of Real pos Neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsForm.lean#L92-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSubOfIsForm.lean#L92-L105

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMulStatement
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompactStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder ENNReal
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.CxForm.HolAtlas.ofReal_posNeg (x y : ℝ) :
    ENNReal.ofReal (x - y) + ENNReal.ofReal (-x) + ENNReal.ofReal y =
      ENNReal.ofReal (-(x - y)) + ENNReal.ofReal x + ENNReal.ofReal (-y) := by sorry
