-- Prove2me | Theorems.hex_7f.hex_47.Thm_PI_UnitaryGroupMassFormula_CntFormula_WbDefH_finrank_perp_add
-- name    : PI.UnitaryGroupMassFormula.CntFormula.WbDefH.finrank_perp_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:14.633226+00:00
-- url     : https://prove2.me/theorems/7f4709dd-d679-5889-8e61-6c62a63c9a8d
-- title:
--   Wb Def H: finrank perp add
-- statement:
--   The Wb Def H construction uses the finrank perp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L73-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardLeOfNonpos.lean#L73-L111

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

theorem PI.UnitaryGroupMassFormula.CntFormula.WbDefH.finrank_perp_add (S : HSpace E) {r : ℕ} (e : Fin r → S.V) (he : LinearIndependent E e) :
    finrank E (Formalism.MainNotions.S.perpS S (Submodule.span E (Set.range e))) + r = S.rank := by sorry
