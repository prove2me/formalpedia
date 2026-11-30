-- Prove2me | Theorems.hex_c2.hex_b4.Thm_Formalism_L2_SG_Pf_wbHaar_of_rhsWLim
-- name    : Formalism.L2.SG.Pf.wbHaar_of_rhsWLim
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:40:23.852392+00:00
-- url     : https://prove2.me/theorems/c2b4982b-3b0f-5f87-9ffe-87aca9b1b99e
-- title:
--   Pf: wb Haar of rhs WLim
-- statement:
--   The Pf construction uses the wb Haar of rhs WLim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstAll.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstAll.lean#L13-L14

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.WB Formalism.L2.SG.Pf.GE

theorem Formalism.L2.SG.Pf.wbHaar_of_rhsWLim (hL : RhsWLim) : WbHaar := by sorry
