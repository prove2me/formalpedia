-- Prove2me | Theorems.hex_66.hex_ba.Thm_Formalism_MainNotions_G_ColumnFamilies_fg_of_integral_on_spanning_duals
-- name    : Formalism.MainNotions.G.ColumnFamilies.fg_of_integral_on_spanning_duals
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:39:33.017261+00:00
-- url     : https://prove2.me/theorems/66ba7d29-3aa7-466e-88be-c98ff1d7afad
-- title:
--   Column Families: fg of integral on spanning duals
-- statement:
--   The Column Families construction uses the fg of integral on spanning duals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ContragredientLatticeFGOfIrreducible.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ContragredientLatticeFGOfIrreducible.lean#L11-L42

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

theorem Formalism.MainNotions.G.ColumnFamilies.fg_of_integral_on_spanning_duals {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
    [FiniteDimensional (KK O) V] (M : Submodule O V) (S : Set (Module.Dual (KK O) V))
    (hS : Submodule.span (KK O) S = ⊤) (hint : ∀ φ ∈ S, ∀ x ∈ M, Oval O (φ x)) : M.FG := by sorry
