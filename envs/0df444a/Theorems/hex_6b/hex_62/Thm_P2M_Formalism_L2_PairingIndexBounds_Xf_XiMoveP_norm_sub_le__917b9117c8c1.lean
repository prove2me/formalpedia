-- Prove2me | Theorems.hex_6b.hex_62.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1
-- name    : P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:47:38.578657+00:00
-- url     : https://prove2.me/theorems/6b62eb77-f4d9-52c0-a3ec-e5cb6f223372
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sub le  917b9117c8c1: P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sub le  917b9117c8c1
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sub le  917b9117c8c1 construction uses the P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P norm sub le  917b9117c8c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L54-L56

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
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1 {x y : ℂ_[p]} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x - y‖ ≤ C := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Xf».«XiMoveP».«norm_sub_le'» := P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_sub_le__917b9117c8c1
