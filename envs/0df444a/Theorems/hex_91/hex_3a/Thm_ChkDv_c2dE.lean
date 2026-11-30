-- Prove2me | Theorems.hex_91.hex_3a.Thm_ChkDv_c2dE
-- name    : ChkDv.c2dE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:12:39.886798+00:00
-- url     : https://prove2.me/theorems/913aecf7-6fcd-5e9f-97c0-a633070682e0
-- title:
--   Chk Dv: c2d E
-- statement:
--   The Chk Dv construction uses the c2d E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L32-L32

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

theorem ChkDv.c2dE : PI.Dv.gram_det_kernel_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.gram_det_kernel_base_level := by sorry
