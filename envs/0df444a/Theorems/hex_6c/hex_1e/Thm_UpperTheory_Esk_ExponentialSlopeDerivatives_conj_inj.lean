-- Prove2me | Theorems.hex_6c.hex_1e.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_conj_inj
-- name    : UpperTheory.Esk.ExponentialSlopeDerivatives.conj_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:44:04.841077+00:00
-- url     : https://prove2.me/theorems/6c1ed029-a41d-4821-bf61-cfd00e566d2d
-- title:
--   Exponential Slope Derivatives: conj inj
-- statement:
--   The Exponential Slope Derivatives construction uses the conj inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L37-L39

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

theorem UpperTheory.Esk.ExponentialSlopeDerivatives.conj_inj (g : PG F) : Function.Injective (fun γ : PG F => g * γ * g⁻¹) := by sorry
