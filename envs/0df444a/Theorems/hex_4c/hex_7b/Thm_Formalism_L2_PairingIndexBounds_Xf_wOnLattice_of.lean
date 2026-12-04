-- Prove2me | Theorems.hex_4c.hex_7b.Thm_Formalism_L2_PairingIndexBounds_Xf_wOnLattice_of
-- name    : Formalism.L2.PairingIndexBounds.Xf.wOnLattice_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:32.778904+00:00
-- url     : https://prove2.me/theorems/4c7bed2c-1647-5b38-ad26-c117fc12da80
-- title:
--   Xf: w On Lattice of
-- statement:
--   The Xf construction uses the w On Lattice of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/LatticeNormPowers/NegOneZpowEqOfParity.lean#L88-L97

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

theorem Formalism.L2.PairingIndexBounds.Xf.wOnLattice_of (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) (D : D7) : wOnLattice D := by sorry
