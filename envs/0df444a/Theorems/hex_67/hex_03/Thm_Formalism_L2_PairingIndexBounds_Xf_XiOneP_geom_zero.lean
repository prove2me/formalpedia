-- Prove2me | Theorems.hex_67.hex_03.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_geom_zero
-- name    : Formalism.L2.PairingIndexBounds.Xf.XiOneP.geom_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:19:56.809274+00:00
-- url     : https://prove2.me/theorems/67033b6b-d560-51d7-9e2f-f4b45d4628b8
-- title:
--   Xi One P: geom zero
-- statement:
--   The Xi One P construction uses the geom zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L495-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/CloseUnitNorms/TestVectorMemSchwartzBruhat.lean#L495-L522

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

theorem Formalism.L2.PairingIndexBounds.Xf.XiOneP.geom_zero (p n : ℕ) (t : ℝ) (k : ℤ) (hk : (p : ℝ) ^ n * t = k) (hnot : ∀ m : ℤ, t ≠ m) :
    ∑ j : Fin (p ^ n), Complex.exp (2 * Real.pi * Complex.I * (((j : ℕ) : ℂ) * (t : ℂ))) = 0 := by sorry
