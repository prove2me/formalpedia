-- Prove2me | Theorems.hex_6e.hex_a5.Thm_Formalism_MainNotions_G_ColumnFamilies_contragredientLatticeFG_of_irreducible
-- name    : Formalism.MainNotions.G.ColumnFamilies.contragredientLatticeFG_of_irreducible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:06.619255+00:00
-- url     : https://prove2.me/theorems/6ea53354-8f31-586f-8a07-00ee0eb568df
-- title:
--   Column Families: contragredient Lattice FG of irreducible
-- statement:
--   The Column Families construction uses the contragredient Lattice FG of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ContragredientLatticeFGOfIrreducible.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ContragredientLatticeFGOfIrreducible.lean#L44-L55

import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Definitions.hex_78.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientLatticeFGOfIrreducible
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

theorem Formalism.MainNotions.G.ColumnFamilies.contragredientLatticeFG_of_irreducible (hIrr : ContragredientIrreducibleGeneratedByHighestWeight) : DeltaFinitelyGenerated := by sorry
