-- Prove2me | Theorems.hex_8f.hex_09.Thm_Formalism_L2_PairingIndexBounds_Xf_cf_sq
-- name    : Formalism.L2.PairingIndexBounds.Xf.cf_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:12.050683+00:00
-- url     : https://prove2.me/theorems/8f090d56-bd5b-54bf-9c4c-1204bfb16d54
-- title:
--   Xf: cf sq
-- statement:
--   The Xf construction uses the cf sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L124-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L124-L130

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

theorem Formalism.L2.PairingIndexBounds.Xf.cf_sq (T : Tor D) (x y : VC D N N') :
    Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf T x y ^ 2 = kap D T x y := by sorry
