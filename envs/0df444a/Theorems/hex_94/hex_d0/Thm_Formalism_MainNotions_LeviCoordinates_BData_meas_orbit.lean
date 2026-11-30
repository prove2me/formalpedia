-- Prove2me | Theorems.hex_94.hex_d0.Thm_Formalism_MainNotions_LeviCoordinates_BData_meas_orbit
-- name    : Formalism.MainNotions.LeviCoordinates.BData.meas_orbit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:56:17.851052+00:00
-- url     : https://prove2.me/theorems/94d08ff6-6057-4d77-92c5-c5ce1edb0b3f
-- title:
--   BData: meas orbit
-- statement:
--   The BData construction uses the meas orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/IdempotentTranslateMeasurable.lean#L59-L66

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

theorem Formalism.MainNotions.LeviCoordinates.BData.meas_orbit (hX : X.Hyp) (v : X.H) : AEStronglyMeasurable (fun y => X.σ (Matrix.of y) v) X.μG := by sorry
