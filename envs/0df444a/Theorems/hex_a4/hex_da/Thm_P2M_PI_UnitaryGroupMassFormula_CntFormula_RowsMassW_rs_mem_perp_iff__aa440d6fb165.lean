-- Prove2me | Theorems.hex_a4.hex_da.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_perp_iff__aa440d6fb165
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_perp_iff__aa440d6fb165
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:53.468127+00:00
-- url     : https://prove2.me/theorems/a4da9938-aaf5-5377-aa8d-aaa955688806
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W rs mem perp iff  aa440d6fb165: P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W rs mem perp iff  aa440d6fb165
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W rs mem perp iff  aa440d6fb165 construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W rs mem perp iff  aa440d6fb165 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RsMemPerpIff.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RsMemPerpIff.lean#L28-L39

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_perp_iff__aa440d6fb165 (y : (VS D).V) : y ∈ perpS (VS D) F0.X ↔ ∀ a, (VS D).hT (F0.e a) y = 0 := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«RowsMassW».«rs_mem_perp_iff'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mem_perp_iff__aa440d6fb165
