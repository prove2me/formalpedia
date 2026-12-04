-- Prove2me | Theorems.hex_8c.hex_8a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_dX
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.dX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:55.435045+00:00
-- url     : https://prove2.me/theorems/8c8ac5aa-3700-5a34-8846-e26cef61c468
-- title:
--   Ctx: d X
-- statement:
--   The Ctx construction uses the d X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L642-L653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L642-L653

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
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.dX (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {Xm : Fin r → Fin r → ℤ_[p]}
    (hX : ∀ i l, ∑ j, tKc D lam (c i j) * zcH (Xm j l) = if i = l then (p : ℂ_[p]) ^ n else 0)
    (j l : Fin r) : tKc D lam (d j l) * (p : ℂ_[p]) ^ n = zcH (Xm j l) := by sorry
