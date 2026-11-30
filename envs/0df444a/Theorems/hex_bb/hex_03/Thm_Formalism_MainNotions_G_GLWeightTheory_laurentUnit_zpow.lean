-- Prove2me | Theorems.hex_bb.hex_03.Thm_Formalism_MainNotions_G_GLWeightTheory_laurentUnit_zpow
-- name    : Formalism.MainNotions.G.GLWeightTheory.laurentUnit_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:51.216163+00:00
-- url     : https://prove2.me/theorems/bb03e638-67dc-55c8-ad01-a4efed3a3c9c
-- title:
--   GLWeight Theory: laurent Unit zpow
-- statement:
--   The GLWeight Theory construction uses the laurent Unit zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LaurentCoefficientsMemProperty.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LaurentCoefficientsMemProperty.lean#L15-L22

import Definitions.hex_5f.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialStableContainsComponents
import Definitions.hex_59.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentCoefficientsMemProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.laurentUnit_zpow (B : Type*) [CommRing B] (w : ℤ) :
    (((laurentUnit B) ^ w : (LaurentPolynomial B)ˣ) : LaurentPolynomial B) = LaurentPolynomial.T w := by sorry
