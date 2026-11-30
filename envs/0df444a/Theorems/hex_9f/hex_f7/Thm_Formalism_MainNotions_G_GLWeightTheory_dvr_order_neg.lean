-- Prove2me | Theorems.hex_9f.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_neg
-- name    : Formalism.MainNotions.G.GLWeightTheory.dvr_order_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:06.933614+00:00
-- url     : https://prove2.me/theorems/9ff7e786-5975-5f2d-aff5-ea4c7d544d51
-- title:
--   GLWeight Theory: dvr order neg
-- statement:
--   The GLWeight Theory construction uses the dvr order neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L47-L49

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.dvr_order_neg (a : O) : dvrOrderNat (-a) = dvrOrderNat a := by sorry
