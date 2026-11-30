-- Prove2me | Theorems.hex_bb.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_unit_product_eq_choose
-- name    : Formalism.MainNotions.G.GLWeightTheory.unit_product_eq_choose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:47.609227+00:00
-- url     : https://prove2.me/theorems/bb8b77e7-372d-5138-93b7-e6d989d7da13
-- title:
--   GLWeight Theory: unit product eq choose
-- statement:
--   The GLWeight Theory construction uses the unit product eq choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L165-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/BinomialExpansionCoeffZeroOfDeg.lean#L165-L180

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.unit_product_eq_choose (P n rho : ℕ) : dUnit P n rho = (((rho + P * n).choose rho : ℕ) : ℚ) := by sorry
