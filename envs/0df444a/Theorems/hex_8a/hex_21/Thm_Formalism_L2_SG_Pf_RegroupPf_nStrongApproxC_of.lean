-- Prove2me | Theorems.hex_8a.hex_21.Thm_Formalism_L2_SG_Pf_RegroupPf_nStrongApproxC_of
-- name    : Formalism.L2.SG.Pf.RegroupPf.nStrongApproxC_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:15.380911+00:00
-- url     : https://prove2.me/theorems/8a2115d8-8ac2-5bd4-a2ab-cc9876a76a68
-- title:
--   Regroup Pf: n Strong Approx C of
-- statement:
--   The Regroup Pf construction uses the n Strong Approx C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfNSA.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfNSA.lean#L18-L25

import Definitions.hex_e3.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfColCover
import Definitions.hex_39.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfNSA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.RegroupPf.nStrongApproxC_of (hD : NDense) : NStrongApproxC := by sorry
