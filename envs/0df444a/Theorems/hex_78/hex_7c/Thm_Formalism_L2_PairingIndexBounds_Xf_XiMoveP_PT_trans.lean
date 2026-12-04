-- Prove2me | Theorems.hex_78.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_PT_trans
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:34:22.508487+00:00
-- url     : https://prove2.me/theorems/787c22b5-d1fc-547c-b179-c6352920c8f3
-- title:
--   PT: trans
-- statement:
--   The PT construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L714-L717
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L714-L717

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.PT.trans {p : ℕ} {S S' : AddSubgroup V} {Np : ℕ} (h : ∀ v ∈ S, ((p : ℂ) ^ Np) • v ∈ S') {x : V}
    (hx : PT p S x) : PT p S' x := by sorry
