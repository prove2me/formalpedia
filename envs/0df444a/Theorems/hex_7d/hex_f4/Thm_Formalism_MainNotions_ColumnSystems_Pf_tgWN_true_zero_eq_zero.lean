-- Prove2me | Theorems.hex_7d.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgWN_true_zero_eq_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tgWN_true_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:53:11.335298+00:00
-- url     : https://prove2.me/theorems/7df445c3-5abd-5910-86e7-312b6e7a9319
-- title:
--   Pf: tg WN true zero eq zero
-- statement:
--   The Pf construction uses the tg WN true zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L198-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L198-L198

import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Definitions.hex_9d.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopWeightFalseZeroEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.tgWN_true_zero_eq_zero (X : Loc) (t : X.TT) : tgWN X ((t, true), 0) = 0 := by sorry
