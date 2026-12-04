-- Prove2me | Theorems.hex_61.hex_98.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_lo_sum_mem
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.lo_sum_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:28.220225+00:00
-- url     : https://prove2.me/theorems/6198951e-3f34-5301-b6a8-266bb7f0a984
-- title:
--   Three Block Frame Inverses: lo sum mem
-- statement:
--   The Three Block Frame Inverses construction uses the lo sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L404-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L404-L428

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
variable {n r : ℕ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.lo_sum_mem {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hP : Formalism.MainNotions.S.IsLoUni P)
    (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (a : Fin (r + 1)) :
    ∑ c, P a c • fam e z c - fam e z a ∈ spanLt e a.1 := by sorry
