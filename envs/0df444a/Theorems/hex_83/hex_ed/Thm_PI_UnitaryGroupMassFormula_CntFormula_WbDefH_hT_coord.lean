-- Prove2me | Theorems.hex_83.hex_ed.Thm_PI_UnitaryGroupMassFormula_CntFormula_WbDefH_hT_coord
-- name    : PI.UnitaryGroupMassFormula.CntFormula.WbDefH.hT_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:55:33.209168+00:00
-- url     : https://prove2.me/theorems/83ed2bc8-f4cf-503e-8cfb-9977c501f6b4
-- title:
--   Wb Def H: h T coord
-- statement:
--   The Wb Def H construction uses the h T coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L15-L23

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_ea.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CTEqConjTranspose
import Definitions.hex_dc.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardLeOfNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Module Formalism.BasicNotions
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.WbDefH
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.CntFormula.WbDefH.hT_coord (S : HSpace E) (x y : S.V) :
    S.hT x y = ∑ i, ∑ j, star (S.frame.repr x i) * (S.gram i j * S.frame.repr y j) := by sorry
