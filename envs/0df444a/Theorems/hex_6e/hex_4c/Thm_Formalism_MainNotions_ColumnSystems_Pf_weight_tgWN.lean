-- Prove2me | Theorems.hex_6e.hex_4c.Thm_Formalism_MainNotions_ColumnSystems_Pf_weight_tgWN
-- name    : Formalism.MainNotions.ColumnSystems.Pf.weight_tgWN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:34:10.002297+00:00
-- url     : https://prove2.me/theorems/6e4c0ddf-be15-591d-98aa-d50584dacff3
-- title:
--   Pf: weight tg WN
-- statement:
--   The Pf construction uses the weight tg WN property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopWeightFalseZeroEqOne.lean#L189-L196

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

theorem Formalism.MainNotions.ColumnSystems.Pf.weight_tgWN (X : Loc) (m : MonH X) : Finsupp.weight (tgWN X) m = ndM X m := by sorry
