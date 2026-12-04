-- Prove2me | Theorems.hex_a5.hex_05.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_mul_EmT
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Em_mul_EmT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:09.074068+00:00
-- url     : https://prove2.me/theorems/a50514ab-98e3-5928-9dea-b6c1171cd5cb
-- title:
--   Three Block Frame Inverses: Em mul Em T
-- statement:
--   The Three Block Frame Inverses construction uses the Em mul Em T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L137-L149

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

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Em_mul_EmT : Em r * (Em r)ᵀ = 1 - Pl r := by sorry
