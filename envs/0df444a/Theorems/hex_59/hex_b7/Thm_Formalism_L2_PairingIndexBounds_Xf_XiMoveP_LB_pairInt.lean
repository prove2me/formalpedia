-- Prove2me | Theorems.hex_59.hex_b7.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.pairInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:36.297244+00:00
-- url     : https://prove2.me/theorems/59b71c0a-be1a-52aa-9105-f11182fa2810
-- title:
--   LB: pair Int
-- statement:
--   The LB construction uses the pair Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L405-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L405-L427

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.pairInt (h : LB D cc δ p La' b) {ξ ξ' : Fin r → D.host.K}
    (hn : ∀ i j, Ip D lam (ξ i * cjK D (ξ' j))) {Np : ℕ} {k : ℤ}
    (hk : (p : ℝ) ^ Np * (Hf D (tor0 D cc δ) (cv D cc δ b ξ) (cv D cc δ b ξ')).im = k) :
    ∃ k' : ℤ, (Hf D (tor0 D cc δ) (cv D cc δ b ξ) (cv D cc δ b ξ')).im = k' := by sorry
