-- Prove2me | Theorems.hex_4d.hex_8a.Thm_Formalism_L2_Theta_VolTieG_hermVolTied
-- name    : Formalism.L2.Theta.VolTieG.hermVolTied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:00.459175+00:00
-- url     : https://prove2.me/theorems/4d8a207d-f9ca-5c29-914e-9bfaf4d0f7a8
-- title:
--   Vol Tie G: herm Vol Tied
-- statement:
--   The Vol Tie G construction uses the herm Vol Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Joints.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Joints.lean#L10-L12

import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Joints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Theta

theorem Formalism.L2.Theta.VolTieG.hermVolTied {D : D7} (h : VolTieG D) : Formalism.L2.Herm.VolumeCompatible D := by sorry
