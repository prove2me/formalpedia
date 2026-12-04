-- Prove2me | Theorems.hex_65.hex_02.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_cv_change
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cv_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:47:34.629189+00:00
-- url     : https://prove2.me/theorems/6502a202-5d78-5e7c-beec-5938898d6894
-- title:
--   Xi Move P: cv change
-- statement:
--   The Xi Move P construction uses the cv change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L345-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L345-L351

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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.cv_change {r : ℕ} {f g : Fin r → Matrix (Fin N') (Fin N) D.host.E} {c : Fin r → Fin r → D.host.K}
    (hc : ∀ j, ee D cc δ g j = cv D cc δ f (fun i => c i j)) (ζ : Fin r → D.host.K) :
    cv D cc δ g ζ = cv D cc δ f (fun i => ∑ j, c i j * ζ j) := by sorry
