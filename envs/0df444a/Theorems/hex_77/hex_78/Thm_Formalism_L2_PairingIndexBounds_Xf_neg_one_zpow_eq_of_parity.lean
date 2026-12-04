-- Prove2me | Theorems.hex_77.hex_78.Thm_Formalism_L2_PairingIndexBounds_Xf_neg_one_zpow_eq_of_parity
-- name    : Formalism.L2.PairingIndexBounds.Xf.neg_one_zpow_eq_of_parity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:47.635528+00:00
-- url     : https://prove2.me/theorems/777874cb-a53b-555d-a689-211c50d842e3
-- title:
--   Xf: neg one zpow eq of parity
-- statement:
--   The Xf construction uses the neg one zpow eq of parity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L53-L55

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.PairingIndexBounds.Xf.neg_one_zpow_eq_of_parity {m m' : ℤ} (h : (Even m ↔ Even m')) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ m' := by sorry
