-- Prove2me | Theorems.hex_c5.hex_df.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_mem_of_coprime
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.mem_of_coprime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:40.90801+00:00
-- url     : https://prove2.me/theorems/c5df25bc-7638-5469-82c6-4e72e35233e9
-- title:
--   Xi Move P: mem of coprime
-- statement:
--   The Xi Move P construction uses the mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L116-L125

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.mem_of_coprime {V : Type*} [AddCommGroup V] [Module ℂ V] (S : AddSubgroup V) {x : V} {s N : ℕ}
    (hs : Nat.Coprime s p) (h1 : (s : ℂ) • x ∈ S) (h2 : ((p : ℂ) ^ N) • x ∈ S) : x ∈ S := by sorry
