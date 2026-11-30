-- Prove2me | Theorems.hex_90.hex_43.Thm_Formalism_MainNotions_LemmaBAlt_laurent_power_mem_filtration
-- name    : Formalism.MainNotions.LemmaBAlt.laurent_power_mem_filtration
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:54:39.516547+00:00
-- url     : https://prove2.me/theorems/9043548d-f570-4cb5-8c5d-3144fefb55d0
-- title:
--   Lemma BAlt: laurent power mem filtration
-- statement:
--   The Lemma BAlt construction uses the laurent power mem filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L911-L912
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L911-L912

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.laurent_power_mem_filtration (e k : ℤ) : laurentPower N n k ∈ (laurentDegreeFiltration N n e).F (e * k) := by sorry
