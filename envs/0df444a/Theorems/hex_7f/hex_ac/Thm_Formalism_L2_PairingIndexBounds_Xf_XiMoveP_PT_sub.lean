-- Prove2me | Theorems.hex_7f.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_sub
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:55:33.479418+00:00
-- url     : https://prove2.me/theorems/7facfbab-1305-5fa0-b1ec-17ccb75bbd49
-- title:
--   PT: sub
-- statement:
--   The PT construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L705-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L705-L712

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.sub {p : ℕ} {S : AddSubgroup V} {x y : V} (hx : PT p S x) (hy : PT p S y) : PT p S (x - y) := by sorry
