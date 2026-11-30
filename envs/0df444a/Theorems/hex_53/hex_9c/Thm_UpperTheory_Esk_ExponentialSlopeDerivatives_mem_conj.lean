-- Prove2me | Theorems.hex_53.hex_9c.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_mem_conj
-- name    : UpperTheory.Esk.ExponentialSlopeDerivatives.mem_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:03:57.331014+00:00
-- url     : https://prove2.me/theorems/539c2e8b-db3d-49fa-ad02-a50db8b2b32d
-- title:
--   Exponential Slope Derivatives: mem conj
-- statement:
--   The Exponential Slope Derivatives construction uses the mem conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfMult.lean#L20-L23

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

theorem UpperTheory.Esk.ExponentialSlopeDerivatives.mem_conj (hB : B1b) (δ : ℝ) (g γ : PG F) (y : D.Y) :
    g * γ * g⁻¹ ∈ A D δ (g • y) ↔ γ ∈ A D δ y := by sorry
