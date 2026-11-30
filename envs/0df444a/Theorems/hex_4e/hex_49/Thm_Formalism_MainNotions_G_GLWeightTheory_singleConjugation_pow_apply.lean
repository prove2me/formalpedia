-- Prove2me | Theorems.hex_4e.hex_49.Thm_Formalism_MainNotions_G_GLWeightTheory_singleConjugation_pow_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.singleConjugation_pow_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:43:13.50998+00:00
-- url     : https://prove2.me/theorems/4e4964de-9404-40ed-ae8a-2a21c0f83059
-- title:
--   GLWeight Theory: single Conjugation pow apply
-- statement:
--   The GLWeight Theory construction uses the single Conjugation pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirPowerScaledInsertDividedPower.lean#L21-L27

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.singleConjugation_pow_apply (E : GLOps n K V) (c i : Fin n) (k : ℕ) (X : Module.End K V) :
    ((singleConjugation E c i) ^ k) X = (E c i) ^ k * (X * (E i c) ^ k) := by sorry
