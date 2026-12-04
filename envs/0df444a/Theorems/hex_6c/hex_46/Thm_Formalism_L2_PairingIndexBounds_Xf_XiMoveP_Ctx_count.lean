-- Prove2me | Theorems.hex_6c.hex_46.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_count
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:48.079204+00:00
-- url     : https://prove2.me/theorems/6c4623a3-cbb7-56b1-843a-19fbb15d7743
-- title:
--   Ctx: count
-- statement:
--   The Ctx construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1275-L1282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L1275-L1282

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.count (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) :
    ∑ y : Fin r → Fin (p ^ n), Ssum D cc δ b₁ ε Φ sg y = (p : ℂ) ^ (n * r) := by sorry
