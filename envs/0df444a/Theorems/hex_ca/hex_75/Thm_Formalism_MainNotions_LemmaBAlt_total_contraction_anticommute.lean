-- Prove2me | Theorems.hex_ca.hex_75.Thm_Formalism_MainNotions_LemmaBAlt_total_contraction_anticommute
-- name    : Formalism.MainNotions.LemmaBAlt.total_contraction_anticommute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:17:40.668725+00:00
-- url     : https://prove2.me/theorems/ca758dba-a149-5bc9-99fa-a1bbff931996
-- title:
--   Lemma BAlt: total contraction anticommute
-- statement:
--   The Lemma BAlt construction uses the total contraction anticommute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L412-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L412-L416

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

theorem Formalism.MainNotions.LemmaBAlt.total_contraction_anticommute (u : Fin n → P) (b : Fin n) : totalContraction u * exteriorContraction P b = -(exteriorContraction P b * totalContraction u) := by sorry
