-- Prove2me | Theorems.hex_9c.hex_de.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_RowMPf_e_mem_perp
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.e_mem_perp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:11.096001+00:00
-- url     : https://prove2.me/theorems/9cde7b67-3a49-5602-b41a-c889d8c30811
-- title:
--   Row MPf: e mem perp
-- statement:
--   The Row MPf construction uses the e mem perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowLatticeMassHolds.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowLatticeMassHolds.lean#L22-L31

import Mathlib
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_cb.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowLatticeMassHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf.e_mem_perp (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (a : Fin D.R.rS) :
    F0.e a ∈ perpS (VS D) F0.X := by sorry
