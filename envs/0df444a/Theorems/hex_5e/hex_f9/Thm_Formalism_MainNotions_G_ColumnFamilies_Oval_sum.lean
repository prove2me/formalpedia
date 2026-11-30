-- Prove2me | Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
-- name    : Formalism.MainNotions.G.ColumnFamilies.Oval.sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:47:45.455077+00:00
-- url     : https://prove2.me/theorems/5ef9e0d6-f739-5ed2-ab68-1bfc4a18bf06
-- title:
--   Oval: sum
-- statement:
--   The Oval construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L139-L140

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.ColumnFamilies.Oval.sum {ι : Type*} (s : Finset ι) (f : ι → KK O) (h : ∀ i ∈ s, Oval O (f i)) : Oval O (∑ i ∈ s, f i) := by sorry
