-- Prove2me | Theorems.hex_ab.hex_ee.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_kap_sum
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiOneP.kap_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:26.235038+00:00
-- url     : https://prove2.me/theorems/abee68e0-9015-5782-981e-0a64b4f67a89
-- title:
--   Xi One P: kap sum
-- statement:
--   The Xi One P construction uses the kap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L784-L802
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L784-L802

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Xf.XiOneP.kap_sum {r : ℕ} (p n : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (x : VC D N N') :
    ∑ a : Fin r → Fin (p ^ n), (kap D (tor0 D cc δ) x (vecN D (tor0 D cc δ) δ p n b a))⁻¹ =
      ∏ i, ∑ j : Fin (p ^ n), Complex.exp (2 * Real.pi * Complex.I *
        (((j : ℕ) : ℂ) * (((Hf D (tor0 D cc δ) x (ee D cc δ b i)).im : ℝ) : ℂ))) := by sorry
