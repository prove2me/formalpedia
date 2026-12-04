-- Prove2me | Theorems.hex_ce.hex_83.Thm_Formalism_L2_SG_Pf_UnipB_latStep_holds
-- name    : Formalism.L2.SG.Pf.UnipB.latStep_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:05:33.505736+00:00
-- url     : https://prove2.me/theorems/ce8370de-5f67-5ca4-b9bb-e8a36e9b95a6
-- title:
--   Unip B: lat Step holds
-- statement:
--   The Unip B construction uses the lat Step holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipLatStepPf.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/UnipLatStepPf.lean#L32-L46

import Mathlib
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_7a.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApproxFinal
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Definitions.hex_db.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.Unip Formalism.L2.SG.TermOp.Vanish
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB

theorem Formalism.L2.SG.Pf.UnipB.latStep_holds {D : D7} (X : HidaSetting D) : LatStepP X := by sorry
