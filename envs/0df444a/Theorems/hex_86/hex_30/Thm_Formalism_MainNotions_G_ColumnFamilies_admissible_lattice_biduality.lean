-- Prove2me | Theorems.hex_86.hex_30.Thm_Formalism_MainNotions_G_ColumnFamilies_admissible_lattice_biduality
-- name    : Formalism.MainNotions.G.ColumnFamilies.admissible_lattice_biduality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:34:39.819983+00:00
-- url     : https://prove2.me/theorems/8630a829-32a3-4bdf-8f1f-10065a71e767
-- title:
--   Column Families: admissible lattice biduality
-- statement:
--   The Column Families construction uses the admissible lattice biduality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LatticeGeneratedLowestWeight.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/LatticeGeneratedLowestWeight.lean#L12-L13

import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Definitions.hex_82.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DividedPowerReverseDividedPowerEqSelf
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
import Definitions.hex_78.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientLatticeFGOfIrreducible
import Definitions.hex_33.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LatticeGeneratedLowestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies

theorem Formalism.MainNotions.G.ColumnFamilies.admissible_lattice_biduality (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.WeylDualityLattice D := by sorry
