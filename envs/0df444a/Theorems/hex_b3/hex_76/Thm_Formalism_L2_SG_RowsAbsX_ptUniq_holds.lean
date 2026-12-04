-- Prove2me | Theorems.hex_b3.hex_76.Thm_Formalism_L2_SG_RowsAbsX_ptUniq_holds
-- name    : Formalism.L2.SG.RowsAbsX.ptUniq_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:56.288601+00:00
-- url     : https://prove2.me/theorems/b3761b97-3481-56c1-b2a3-88ce96ddef55
-- title:
--   Rows Abs X: pt Uniq holds
-- statement:
--   The Rows Abs X construction uses the pt Uniq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsPt.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsPt.lean#L33-L33

import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_7a.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermDef
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.RowsAbsX.ptUniq_holds : PtUniq X Y u u' := by sorry
