-- Prove2me | Theorems.hex_b9.hex_e9.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Gm_mulVec_inr
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Gm_mulVec_inr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:05:24.791283+00:00
-- url     : https://prove2.me/theorems/b9e92b4c-aadf-52b1-b99a-642de20d78a2
-- title:
--   Three Block Frame Inverses: Gm mul Vec inr
-- statement:
--   The Three Block Frame Inverses construction uses the Gm mul Vec inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L398-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L398-L400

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

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Gm_mulVec_inr (s : ℂ) (w : Fin (r + 1) ⊕ Fin r → ℂ) (b : Fin r) :
    (Gm s *ᵥ w) (Sum.inr b) = w (Sum.inl (Fin.castSucc b)) := by sorry
