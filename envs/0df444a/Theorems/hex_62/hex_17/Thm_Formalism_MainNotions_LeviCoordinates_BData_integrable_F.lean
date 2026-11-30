-- Prove2me | Theorems.hex_62.hex_17.Thm_Formalism_MainNotions_LeviCoordinates_BData_integrable_F
-- name    : Formalism.MainNotions.LeviCoordinates.BData.integrable_F
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:40.507997+00:00
-- url     : https://prove2.me/theorems/62179434-29fc-581f-8ee5-9167e28574fd
-- title:
--   BData: integrable F
-- statement:
--   The BData construction uses the integrable F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L90-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L90-L96

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}

theorem Formalism.MainNotions.LeviCoordinates.BData.integrable_F (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) (he : X.ConvolutionKernelIntegrable)
    {x g : Mat X.k X.r} (hx : x ∈ X.G) (hg : g ∈ X.G) :
    Integrable (fun y => X.E2 g (Matrix.of y) • X.Φ B χ (x * Matrix.of y)) X.μG := by sorry
