-- Prove2me | Theorems.hex_9e.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_gLinv_mul_gL
-- name    : Formalism.MainNotions.G.GLWeightTheory.flt_gLinv_mul_gL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:30:41.403826+00:00
-- url     : https://prove2.me/theorems/9ed730ec-9929-54f6-bbe2-167a66249abe
-- title:
--   GLWeight Theory: flt g Linv mul g L
-- statement:
--   The GLWeight Theory construction uses the flt g Linv mul g L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivativeValuationBounds.lean#L417-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivativeValuationBounds.lean#L417-L431

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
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

theorem Formalism.MainNotions.G.GLWeightTheory.flt_gLinv_mul_gL (R : Type*) [CommRing R] (n : ℕ) : gLinv R n * gL R n = 1 := by sorry
