-- Prove2me | Theorems.hex_c6.hex_be.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cjK_cjK
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cjK_cjK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:37.31488+00:00
-- url     : https://prove2.me/theorems/c6be5c94-c1c1-5538-a413-2b6681fddcd5
-- title:
--   Xi Move P: cj K cj K
-- statement:
--   The Xi Move P construction uses the cj K cj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L18-L18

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cjK_cjK (a : D.host.K) : cjK D (cjK D a) = a := by sorry
