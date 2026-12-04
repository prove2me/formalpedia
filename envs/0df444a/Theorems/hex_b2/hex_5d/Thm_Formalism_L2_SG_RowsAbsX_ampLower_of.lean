-- Prove2me | Theorems.hex_b2.hex_5d.Thm_Formalism_L2_SG_RowsAbsX_ampLower_of
-- name    : Formalism.L2.SG.RowsAbsX.ampLower_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:29.012532+00:00
-- url     : https://prove2.me/theorems/b25df075-4554-50e6-82e2-169c89122a24
-- title:
--   Rows Abs X: amp Lower of
-- statement:
--   The Rows Abs X construction uses the amp Lower of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsAmp.lean#L25-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RowsAbsAmp.lean#L25-L55

import Definitions.hex_0b.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsX
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_44.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RowsAbsAmp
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsAbsX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.RowsAbsX.ampLower_of (hV : 0 < X.volK2) (hc : 0 < Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X X u (Y.FN u))
    (hc' : 0 < Formalism.L2.SG.PoincareInHH.PoincareSetting.c0X X u' (Y.FN u'))
    (hA : Formalism.L2.SG.PairVal.AutFin D (X.Fu u) (Y.what₂ u)) (hA' : Formalism.L2.SG.PairVal.AutFin D (X.Fu u') (Y.what₂ u')) :
    AmpLower X Y u u' := by sorry
