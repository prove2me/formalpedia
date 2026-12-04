-- Prove2me | Theorems.hex_70.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Xf_hfInt_of
-- name    : Formalism.L2.PairingIndexBounds.Xf.hfInt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:48.324152+00:00
-- url     : https://prove2.me/theorems/70f29a02-2e9c-5c62-8a26-e6c1827f1ffa
-- title:
--   Xf: hf Int of
-- statement:
--   The Xf construction uses the hf Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L20-L24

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

theorem Formalism.L2.PairingIndexBounds.Xf.hfInt_of (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
    (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (hL : admitted D N N' L L') :
    Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt (tor0 D cc δ) (La D (tor0 D cc δ) L L') := by sorry
