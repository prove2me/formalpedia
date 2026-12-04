-- Prove2me | Theorems.hex_59.hex_8a.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Mm_gram
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Mm_gram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:38.616151+00:00
-- url     : https://prove2.me/theorems/598abe11-e749-57cc-a73e-82315b6e2fc6
-- title:
--   Three Block Frame Inverses: Mm gram
-- statement:
--   The Three Block Frame Inverses construction uses the Mm gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L226-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L226-L310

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
variable {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Mm_gram (hP : Formalism.MainNotions.S.IsLoUni P) {t : ℂ} (ht : t ≠ 0) (hts : star t = t) :
    (Mm t P)ᴴ * Gm t * Mm t P = Gm t := by sorry
