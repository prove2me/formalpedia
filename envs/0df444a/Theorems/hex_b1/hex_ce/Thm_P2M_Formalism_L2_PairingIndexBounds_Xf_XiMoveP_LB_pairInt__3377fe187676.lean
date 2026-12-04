-- Prove2me | Theorems.hex_b1.hex_ce.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
-- name    : P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:47:46.590953+00:00
-- url     : https://prove2.me/theorems/b1cea40a-6493-53ff-a1b7-7ef94de51f88
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB pair Int  3377fe187676: P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB pair Int  3377fe187676
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB pair Int  3377fe187676 construction uses the P2 M Formalism L2 Pairing Index Bounds Xf Xi Move P LB pair Int  3377fe187676 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L733-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/XiMove.lean#L733-L741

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

theorem P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676 (h : LB D cc δ p La b) (lam : Qbar →+* ℂ_[p]) {ξ ξ' : Fin r → D.host.K}
    (hn : ∀ i j, Ip D lam (ξ i * cjK D (ξ' j))) (h1 : PT p La (cv D cc δ b ξ)) (h2 : PT p La (cv D cc δ b ξ')) :
    cv D cc δ b ξ' ∈ imIntSub (tor0 D cc δ) (cv D cc δ b ξ) := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Xf».«XiMoveP».«LB».«pairInt'» := P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_pairInt__3377fe187676
