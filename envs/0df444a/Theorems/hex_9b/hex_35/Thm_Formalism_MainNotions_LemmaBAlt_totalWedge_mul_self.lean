-- Prove2me | Theorems.hex_9b.hex_35.Thm_Formalism_MainNotions_LemmaBAlt_totalWedge_mul_self
-- name    : Formalism.MainNotions.LemmaBAlt.totalWedge_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:21:38.87361+00:00
-- url     : https://prove2.me/theorems/9b35eb3e-9b36-4fce-bc88-0cb4be12f9f7
-- title:
--   Lemma BAlt: total Wedge mul self
-- statement:
--   The Lemma BAlt construction uses the total Wedge mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L438-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L438-L443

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
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.totalWedge_mul_self (v : Fin n → P) : totalWedge v * totalWedge v = 0 := by sorry
