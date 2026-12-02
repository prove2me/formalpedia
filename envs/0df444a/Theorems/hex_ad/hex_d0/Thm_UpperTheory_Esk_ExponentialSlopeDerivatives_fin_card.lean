-- Prove2me | Theorems.hex_ad.hex_d0.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_fin_card
-- name    : UpperTheory.Esk.ExponentialSlopeDerivatives.fin_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:04:14.169482+00:00
-- url     : https://prove2.me/theorems/add0014f-0a9a-4b42-84c8-0817d3ae7427
-- title:
--   Exponential Slope Derivatives: fin card
-- statement:
--   The Exponential Slope Derivatives construction uses the fin card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L41-L44

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_45.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ExponentialSlopeDerivatives
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)

theorem UpperTheory.Esk.ExponentialSlopeDerivatives.fin_card (hB : B1b) (δ : ℝ) (g : PG F) (y : D.Y) :
    ((A D δ (g • y)).Finite ↔ (A D δ y).Finite) ∧ (A D δ (g • y)).ncard = (A D δ y).ncard := by sorry
