-- Prove2me | Theorems.hex_cc.hex_fe.Thm_Formalism_MainNotions_G_ColumnFamilies_nablaDualLattice_of_irreducible_lowest_generated
-- name    : Formalism.MainNotions.G.ColumnFamilies.nablaDualLattice_of_irreducible_lowest_generated
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:30:06.655133+00:00
-- url     : https://prove2.me/theorems/ccfe30e0-8956-5627-9916-ae4e8cd81d61
-- title:
--   Column Families: nabla Dual Lattice of irreducible lowest generated
-- statement:
--   The Column Families construction uses the nabla Dual Lattice of irreducible lowest generated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L38-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L38-L112

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.nablaDualLattice_of_irreducible_lowest_generated (hIrr : ContragredientIrreducibleGeneratedByHighestWeight) (hLow : DualFunctionalInjectiveOnLowestWeightSpace) (hGen : DeltaGeneratedByLowestWeightVector) : NablaContragredientEqDualLatticeDelta := by sorry
