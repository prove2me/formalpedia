-- Prove2me | Theorems.hex_c4.hex_6e.Thm_GlobalTheory_TorsionForm_HeatConj_vecMul_inv_vecMul
-- name    : GlobalTheory.TorsionForm.HeatConj.vecMul_inv_vecMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:04:26.60914+00:00
-- url     : https://prove2.me/theorems/c46e479f-b1ca-5f89-9ca4-96dedb7d2b3a
-- title:
--   Heat Conj: vec Mul inv vec Mul
-- statement:
--   The Heat Conj construction uses the vec Mul inv vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodDatumCurvatureIntegralChange.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodDatumCurvatureIntegralChange.lean#L49-L51

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_69.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransformStatement
import Definitions.hex_8f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureReframedMetricEqStatement
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEqStatement
import Definitions.hex_d4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodDatumCurvatureIntegralChange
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
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HeatConj

theorem GlobalTheory.TorsionForm.HeatConj.vecMul_inv_vecMul {g : ℕ} (D : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit D) (y : Fin g → ℂ) :
    y ᵥ* D⁻¹ ᵥ* D = y := by sorry
