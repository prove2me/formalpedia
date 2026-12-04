-- Prove2me | Theorems.hex_ac.hex_f5.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_PhiJPhi_apply
-- name    : Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.PhiJPhi_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:06:00.561287+00:00
-- url     : https://prove2.me/theorems/acf5c834-2002-50c9-8a9d-651445002c1a
-- title:
--   Three Block Frame Inverses: Phi JPhi apply
-- statement:
--   The Three Block Frame Inverses construction uses the Phi JPhi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L351-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean#L351-L356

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

theorem Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.PhiJPhi_apply (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (i j : Fin (r + 1) ⊕ Fin r) :
    ((Phi e f z)ᴴ * Formalism.REAL.Jm ε * Phi e f z) i j =
      hJ ε (Sum.elim (fam e z) f i) (Sum.elim (fam e z) f j) := by sorry
