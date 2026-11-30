-- Prove2me | Theorems.hex_69.hex_9f.Thm_Formalism_L2_PairingIndexBounds_Ent_UnitColumnMinors_unit_cols_det_zero
-- name    : Formalism.L2.PairingIndexBounds.Ent.UnitColumnMinors.unit_cols_det_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:29:34.829461+00:00
-- url     : https://prove2.me/theorems/699f4ced-0f60-49a0-9fc2-d26f487ba3b9
-- title:
--   Unit Column Minors: unit cols det zero
-- statement:
--   The Unit Column Minors construction uses the unit cols det zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/HighestVectorFullHolds.lean#L21-L30

import Definitions.hex_08.hex_c1.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_UnitColsZero
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.UnitColumnMinors

theorem Formalism.L2.PairingIndexBounds.Ent.UnitColumnMinors.unit_cols_det_zero (A : Type) [CommRing A] (n l : ℕ) (I : Fin (n - l) → Fin n)
    (hI : ¬ Function.Injective I) (z : Fin n → ℕ → A) : (catM l (unitM A I) z).det = 0 := by sorry
