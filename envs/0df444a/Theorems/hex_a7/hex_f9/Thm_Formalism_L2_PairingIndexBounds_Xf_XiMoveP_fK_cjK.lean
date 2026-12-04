-- Prove2me | Theorems.hex_a7.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_fK_cjK
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.fK_cjK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:34:23.610914+00:00
-- url     : https://prove2.me/theorems/a7f90b89-77af-5829-b514-55c93b1bcb39
-- title:
--   Xi Move P: f K cj K
-- statement:
--   The Xi Move P construction uses the f K cj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L22-L23

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable (D : D7)

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.fK_cjK (a : D.host.K) : fK D (cjK D a) = starRingEnd ℂ (fK D a) := by sorry
