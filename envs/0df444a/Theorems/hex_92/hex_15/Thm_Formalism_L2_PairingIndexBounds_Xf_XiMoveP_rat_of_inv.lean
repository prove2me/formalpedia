-- Prove2me | Theorems.hex_92.hex_15.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_rat_of_inv
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.rat_of_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:45.765841+00:00
-- url     : https://prove2.me/theorems/9215dbc6-488f-5208-8776-ceb80cf4c903
-- title:
--   Xi Move P: rat of inv
-- statement:
--   The Xi Move P construction uses the rat of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L518-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L518-L550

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
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.rat_of_inv (Cm : Matrix (Fin r) (Fin r) ℂ_[p]) (X : Fin r → Fin r → ℤ_[p]) (n : ℕ)
    (h : ∀ i l, ∑ j, Cm i j * zc (X j l) = if i = l then (p : ℂ_[p]) ^ n else 0)
    (hC : ∀ i j, ‖Cm i j‖ ≤ 1) : ∃ Y : Fin r → Fin r → ℤ_[p], ∀ i j, Cm i j = zc (Y i j) := by sorry
