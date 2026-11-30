-- Prove2me | Theorems.hex_95.hex_b8.Thm_ChkDv_c4b
-- name    : ChkDv.c4b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:16:46.977288+00:00
-- url     : https://prove2.me/theorems/95b8aa4c-4892-4697-a60c-b44ec26c737f
-- title:
--   Chk Dv: c4b
-- statement:
--   The Chk Dv construction uses the c4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L56-L57

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions

theorem ChkDv.c4b (C : ℝ) : PI.Dv.Conclusion4b C → Formalism.MainNotions.PrimeDegreeVariant.Conclusion4b C := by sorry
