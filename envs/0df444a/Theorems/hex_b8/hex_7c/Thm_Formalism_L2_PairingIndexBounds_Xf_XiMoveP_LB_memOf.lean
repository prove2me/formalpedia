-- Prove2me | Theorems.hex_b8.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.memOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:44.035134+00:00
-- url     : https://prove2.me/theorems/b87c3fee-7e52-532b-9c2e-3756befbfde3
-- title:
--   LB: mem Of
-- statement:
--   The LB construction uses the mem Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L388-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L388-L396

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
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {La' : AddSubgroup (VC D N N')} {r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.memOf (h : LB D cc δ p La' b) {ξ : Fin r → D.host.K} (hξ : ∀ i, Ip D lam (ξ i)) {Np : ℕ}
    (hN : ((p : ℂ) ^ Np) • cv D cc δ b ξ ∈ La') : cv D cc δ b ξ ∈ La' := by sorry
