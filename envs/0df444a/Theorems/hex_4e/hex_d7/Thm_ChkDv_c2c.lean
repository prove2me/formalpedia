-- Prove2me | Theorems.hex_4e.hex_d7.Thm_ChkDv_c2c
-- name    : ChkDv.c2c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:16:36.594554+00:00
-- url     : https://prove2.me/theorems/4ed7586c-b29f-4b6f-8fef-2f21a15c9d76
-- title:
--   Chk Dv: c2c
-- statement:
--   The Chk Dv construction uses the c2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L42-L43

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

theorem ChkDv.c2c : PI.Dv.ProjC → PI.Dv.GLatProj → Formalism.MainNotions.PrimeDegreeVariant.kernel_index_full_lattice := by sorry
