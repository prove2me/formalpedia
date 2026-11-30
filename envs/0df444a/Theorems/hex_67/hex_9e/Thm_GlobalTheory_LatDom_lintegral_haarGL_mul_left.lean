-- Prove2me | Theorems.hex_67.hex_9e.Thm_GlobalTheory_LatDom_lintegral_haarGL_mul_left
-- name    : GlobalTheory.LatDom.lintegral_haarGL_mul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:24:44.443836+00:00
-- url     : https://prove2.me/theorems/679ec6b5-8400-578f-875c-58c5c7fe0c87
-- title:
--   Lat Dom: lintegral haar GL mul left
-- statement:
--   The Lat Dom construction uses the lintegral haar GL mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L92-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L92-L128

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.LatDom.lintegral_haarGL_mul_left (γ : MatInf E j) (hγ : 0 < detNorm E j γ) (F : MatInf E j → ENNReal)
    (hF : Measurable F) : ∫⁻ x, F (γ * x) ∂(haarGL E j) = ∫⁻ x, F x ∂(haarGL E j) := by sorry
