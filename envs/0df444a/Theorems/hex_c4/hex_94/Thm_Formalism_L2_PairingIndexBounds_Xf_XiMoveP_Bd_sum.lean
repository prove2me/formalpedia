-- Prove2me | Theorems.hex_c4.hex_94.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_sum
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:47:46.559819+00:00
-- url     : https://prove2.me/theorems/c494467a-461d-57a0-9c17-6ff3adb60008
-- title:
--   Bd: sum
-- statement:
--   The Bd construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L306-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L306-L309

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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.sum {ι : Type*} (s : Finset ι) {a : ι → D.host.K} {e1 e2 : ℤ} (ha : ∀ i ∈ s, Bd D lam (a i) e1 e2) :
    Bd D lam (∑ i ∈ s, a i) e1 e2 := by sorry
