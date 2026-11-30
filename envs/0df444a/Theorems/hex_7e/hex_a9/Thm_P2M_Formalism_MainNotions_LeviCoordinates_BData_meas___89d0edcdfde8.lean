-- Prove2me | Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
-- name    : P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:02.582067+00:00
-- url     : https://prove2.me/theorems/7ea91f87-33de-5138-bb28-13c9b6f4b4b5
-- title:
--   P2 M Formalism Main Notions Levi Coordinates BData meas   89d0edcdfde8: P2 M Formalism Main Notions Levi Coordinates BData meas   89d0edcdfde8
-- statement:
--   The P2 M Formalism Main Notions Levi Coordinates BData meas   89d0edcdfde8 construction uses the P2 M Formalism Main Notions Levi Coordinates BData meas   89d0edcdfde8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L68-L70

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

theorem P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8 (hX : X.Hyp) {B : X.H → X.Vp} {χ : Mat X.k X.r → ℝ} (hχ : X.IsCut B χ) {x : Mat X.k X.r} (hx : x ∈ X.G) :
    AEStronglyMeasurable (fun y => X.Φ B χ (x * Matrix.of y)) X.μG := by sorry

alias «Formalism».«MainNotions».«LeviCoordinates».«BData».«meas_Φ» := P2M_Formalism_MainNotions_LeviCoordinates_BData_meas___89d0edcdfde8
