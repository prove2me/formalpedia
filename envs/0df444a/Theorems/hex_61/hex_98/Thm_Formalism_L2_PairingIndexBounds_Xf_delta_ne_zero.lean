-- Prove2me | Theorems.hex_61.hex_98.Thm_Formalism_L2_PairingIndexBounds_Xf_delta_ne_zero
-- name    : Formalism.L2.PairingIndexBounds.Xf.delta_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:39.199395+00:00
-- url     : https://prove2.me/theorems/61988e29-74c6-519d-ae48-03619677d3d1
-- title:
--   Xf: delta ne zero
-- statement:
--   The Xf construction uses the delta ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L12-L18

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

theorem Formalism.L2.PairingIndexBounds.Xf.delta_ne_zero (D : D7) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hcc : IsCurveIdeal D cc)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : δ ≠ 0 := by sorry
