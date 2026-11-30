-- Prove2me | Theorems.hex_b2.hex_bb.Thm_Formalism_MainNotions_G_GLWeightTheory_binomialFunctions_shift_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomialFunctions_shift_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:21.535771+00:00
-- url     : https://prove2.me/theorems/b2bb5f40-1946-5dd9-80bf-39da9f55038c
-- title:
--   GLWeight Theory: binomial Functions shift mem
-- statement:
--   The GLWeight Theory construction uses the binomial Functions shift mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L13-L22

import Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
import Definitions.hex_b9.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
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

theorem Formalism.MainNotions.G.GLWeightTheory.binomialFunctions_shift_mem (s : ℤ) (k : ℕ) : (fun w : ℤ => Ring.choose (w + s) k) ∈ binomialFunctions := by sorry
