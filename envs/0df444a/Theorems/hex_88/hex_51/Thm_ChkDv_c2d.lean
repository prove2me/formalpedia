-- Prove2me | Theorems.hex_88.hex_51.Thm_ChkDv_c2d
-- name    : ChkDv.c2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:12:35.761161+00:00
-- url     : https://prove2.me/theorems/8851aaef-7521-509c-b45c-9e4e6384247b
-- title:
--   Chk Dv: c2d
-- statement:
--   The Chk Dv construction uses the c2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/ExplicitFormulaCounts/DvConv.lean#L45-L47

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

theorem ChkDv.c2d : PI.Dv.gram_det_kernel_base_level → PI.Dv.GLatProj → PI.Dv.GLatHerm → Formalism.MainNotions.PrimeDegreeVariant.gram_det_kernel_dual_lattice := by sorry
