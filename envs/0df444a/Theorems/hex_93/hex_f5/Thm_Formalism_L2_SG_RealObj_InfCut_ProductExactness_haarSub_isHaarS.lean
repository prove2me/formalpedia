-- Prove2me | Theorems.hex_93.hex_f5.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_haarSub_isHaarS
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.haarSub_isHaarS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:48:10.556147+00:00
-- url     : https://prove2.me/theorems/93f5989c-4ca0-5182-bbe8-77486dd73e77
-- title:
--   Product Exactness: haar Sub is Haar S
-- statement:
--   The Product Exactness construction uses the haar Sub is Haar S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarSubIsHaarS.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarSubIsHaarS.lean#L18-L41

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_a9.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarSubIsHaarS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n : ℕ} {ε : Fin n → Bool}

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.haarSub_isHaarS (G : Subgroup (Formalism.REAL.UJ ε)) (hG : IsClosed (G : Set (Formalism.REAL.UJ ε))) :
    IsHaarS (G : Set (Formalism.REAL.UJ ε)) (haarSub G hG) := by sorry
