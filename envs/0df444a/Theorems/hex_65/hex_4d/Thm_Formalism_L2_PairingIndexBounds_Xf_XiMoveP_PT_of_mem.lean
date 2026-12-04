-- Prove2me | Theorems.hex_65.hex_4d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_of_mem
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:36.772935+00:00
-- url     : https://prove2.me/theorems/654d0fed-ced9-56fe-a12b-263e4da0387a
-- title:
--   PT: of mem
-- statement:
--   The PT construction uses the of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L703-L703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L703-L703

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.of_mem {p : ℕ} {S : AddSubgroup V} {v : V} (hv : v ∈ S) : PT p S v := by sorry
