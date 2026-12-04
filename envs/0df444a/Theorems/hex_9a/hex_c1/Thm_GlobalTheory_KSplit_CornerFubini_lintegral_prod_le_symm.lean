-- Prove2me | Theorems.hex_9a.hex_c1.Thm_GlobalTheory_KSplit_CornerFubini_lintegral_prod_le_symm
-- name    : GlobalTheory.KSplit.CornerFubini.lintegral_prod_le_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:04:56.405847+00:00
-- url     : https://prove2.me/theorems/9ac1b223-0fad-5df8-8a72-0a8c2c7ee22a
-- title:
--   Corner Fubini: lintegral prod le symm
-- statement:
--   The Corner Fubini construction uses the lintegral prod le symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L8-L12

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ea.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMatrixFirstRowColumn
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
open GlobalTheory GlobalTheory.KSplit GlobalTheory.KSplit.CornerFubini

theorem GlobalTheory.KSplit.CornerFubini.lintegral_prod_le_symm {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (f : α × β → ℝ≥0∞) :
    ∫⁻ z, f z ∂(μ.prod ν) ≤ ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν := by sorry
