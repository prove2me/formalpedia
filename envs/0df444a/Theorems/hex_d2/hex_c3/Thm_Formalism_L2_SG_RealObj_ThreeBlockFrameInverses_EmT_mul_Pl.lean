-- Prove2me | Theorems.hex_d2.hex_c3.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_mul_Pl
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.EmT_mul_Pl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:02.288869+00:00
-- url     : https://prove2.me/theorems/d2c379fc-48fa-5d2e-ad04-c0b522df8a61
-- title:
--   Three Block Frame Inverses: Em T mul Pl
-- statement:
--   The Three Block Frame Inverses construction uses the Em T mul Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L98-L105

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {r : ℕ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.EmT_mul_Pl : (Em r)ᵀ * Pl r = 0 := by sorry
