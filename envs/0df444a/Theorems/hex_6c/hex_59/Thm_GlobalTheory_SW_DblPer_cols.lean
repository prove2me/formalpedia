-- Prove2me | Theorems.hex_6c.hex_59.Thm_GlobalTheory_SW_DblPer_cols
-- name    : GlobalTheory.SW.DblPer.cols
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:46:27.95805+00:00
-- url     : https://prove2.me/theorems/6c59d880-a93d-53ac-afe3-3b33058a7655
-- title:
--   Dbl Per: cols
-- statement:
--   The Dbl Per construction uses the cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L177-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L177-L183

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPer.cols {n : ℕ} (y₁ y₂ : Matrix (Fin n) (Fin r) E) :
    Matrix.fromCols y₁ y₂ * dblT X =
      Matrix.fromCols (y₁ - y₂) ((X.κ0 / 4) • ((y₁ + y₂) * X.Gm)) := by sorry
