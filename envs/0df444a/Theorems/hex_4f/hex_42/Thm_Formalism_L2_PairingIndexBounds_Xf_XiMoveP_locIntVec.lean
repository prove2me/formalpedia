-- Prove2me | Theorems.hex_4f.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_locIntVec
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.locIntVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:56.96215+00:00
-- url     : https://prove2.me/theorems/4f4208bb-e1d1-5d03-ae29-2525c0c32084
-- title:
--   Xi Move P: loc Int Vec
-- statement:
--   The Xi Move P construction uses the loc Int Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L97-L105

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.locIntVec {ι : Type*} [Fintype ι] (a : ι → D.host.K) (h : ∀ i, Ip D lam (a i)) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ u : ι → 𝓞 D.host.K, ∀ i, (s : D.host.K) * a i = (u i : D.host.K) := by sorry
