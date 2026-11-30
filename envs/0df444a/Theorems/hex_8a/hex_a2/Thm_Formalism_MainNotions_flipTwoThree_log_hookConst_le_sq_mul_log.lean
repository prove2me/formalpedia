-- Prove2me | Theorems.hex_8a.hex_a2.Thm_Formalism_MainNotions_flipTwoThree_log_hookConst_le_sq_mul_log
-- name    : Formalism.MainNotions.flipTwoThree.log_hookConst_le_sq_mul_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:09.205401+00:00
-- url     : https://prove2.me/theorems/8aa26a85-ad0f-5c64-af26-64cc5ca2d455
-- title:
--   flip Two Three: log hook Const le sq mul log
-- statement:
--   The flip Two Three construction uses the log hook Const le sq mul log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L104-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/SlopeMaxOpenOfHookTwoLeV.lean#L104-L129

import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Definitions.hex_af.hex_81.Def_Formalism_GradedWeylDivisibility_StatementB
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.log_hookConst_le_sq_mul_log (hH : HookBound) (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    Real.log (cNu ((D.fm u).lam 0 τ).natW) ≤ (D.R.k : ℝ) ^ 2 * Real.log (firstColumnSpread D u τ + D.R.k) := by sorry
