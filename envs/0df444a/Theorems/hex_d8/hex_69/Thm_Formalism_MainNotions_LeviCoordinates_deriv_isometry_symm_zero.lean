-- Prove2me | Theorems.hex_d8.hex_69.Thm_Formalism_MainNotions_LeviCoordinates_deriv_isometry_symm_zero
-- name    : Formalism.MainNotions.LeviCoordinates.deriv_isometry_symm_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:20:08.734123+00:00
-- url     : https://prove2.me/theorems/d8697da4-ec88-5ed8-95cb-9c312aa115a6
-- title:
--   Levi Coordinates: deriv isometry symm zero
-- statement:
--   The Levi Coordinates construction uses the deriv isometry symm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/OrderedAtRanksOfPositionChange.lean#L71-L82

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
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
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

theorem Formalism.MainNotions.LeviCoordinates.deriv_isometry_symm_zero (U : H ≃ₗᵢ[ℂ] H') (f : ℝ → H') :
    deriv (fun t => U.symm (f t)) 0 = U.symm (deriv f 0) := by sorry
