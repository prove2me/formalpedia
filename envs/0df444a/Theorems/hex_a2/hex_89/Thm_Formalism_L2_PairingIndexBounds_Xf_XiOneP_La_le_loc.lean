-- Prove2me | Theorems.hex_a2.hex_89.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_La_le_loc
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiOneP.La_le_loc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:03:07.138239+00:00
-- url     : https://prove2.me/theorems/a2890d66-a280-54cb-83ff-316cbb287566
-- title:
--   Xi One P: La le loc
-- statement:
--   The Xi One P construction uses the La le loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L692-L710
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L692-L710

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiOneP.La_le_loc (hPsi : InducedCMType D) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {r : ℕ}
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} {p : ℕ} (hLoc : LocBasis D p (YYl D L L') b) :
    La D (tor0 D cc δ) L L' ≤ locSub D cc δ p b := by sorry
