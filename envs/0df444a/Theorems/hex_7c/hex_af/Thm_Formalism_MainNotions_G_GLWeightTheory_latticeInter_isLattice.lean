-- Prove2me | Theorems.hex_7c.hex_af.Thm_Formalism_MainNotions_G_GLWeightTheory_latticeInter_isLattice
-- name    : Formalism.MainNotions.G.GLWeightTheory.latticeInter_isLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:52.400033+00:00
-- url     : https://prove2.me/theorems/7caf68bd-6724-5087-8cd2-bcbb4b78f718
-- title:
--   GLWeight Theory: lattice Inter is Lattice
-- statement:
--   The GLWeight Theory construction uses the lattice Inter is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsClearDenominators.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsClearDenominators.lean#L25-L43

import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightProjectionDiagonalApplyEqSmul
import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_d5.hex_85.Def_Lemmata_GeneralBFactLeftAltForm_MQ
import Definitions.hex_0b.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsClearDenominators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {W : Type} [AddCommGroup W] [Module (KK O) W] [Module O W] [IsScalarTower O (KK O) W]

theorem Formalism.MainNotions.G.GLWeightTheory.latticeInter_isLattice (M : Submodule O W) (hfg : M.FG) (hMQ : MQ (K := KK O) M = ⊤) (L : Submodule (KK O) W) :
    Submodule.IsLattice (KK O) (latticeInter M L) := by sorry
