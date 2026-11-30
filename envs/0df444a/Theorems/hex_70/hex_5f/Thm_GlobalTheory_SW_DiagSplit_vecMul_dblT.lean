-- Prove2me | Theorems.hex_70.hex_5f.Thm_GlobalTheory_SW_DiagSplit_vecMul_dblT
-- name    : GlobalTheory.SW.DiagSplit.vecMul_dblT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:27:30.821079+00:00
-- url     : https://prove2.me/theorems/705f6e24-cff2-47b0-a037-a30920316e95
-- title:
--   Diag Split: vec Mul dbl T
-- statement:
--   The Diag Split construction uses the vec Mul dbl T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L196-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledLatticeSplit.lean#L196-L205

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DiagSplit
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
variable [IsCMField E]
variable (X : Data E r)
variable {X}

theorem GlobalTheory.SW.DiagSplit.vecMul_dblT (y₁ y₂ : Fin r → E) : Sum.elim y₁ y₂ ᵥ* dblT X =
    Sum.elim (y₁ - y₂) ((1 / 2 : E) • ((y₁ + y₂) ᵥ* skew X)) := by sorry
