-- Prove2me | Theorems.hex_6d.hex_80.Thm_Formalism_MainNotions_LemmaBAlt_total_wedge_anticommute_wedge
-- name    : Formalism.MainNotions.LemmaBAlt.total_wedge_anticommute_wedge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:22:25.70411+00:00
-- url     : https://prove2.me/theorems/6d80f2cf-b5e0-40d6-8331-93c700debf88
-- title:
--   Lemma BAlt: total wedge anticommute wedge
-- statement:
--   The Lemma BAlt construction uses the total wedge anticommute wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L406-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L406-L410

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

theorem Formalism.MainNotions.LemmaBAlt.total_wedge_anticommute_wedge (v : Fin n → P) (b : Fin n) : totalWedge v * exteriorWedge P b = -(exteriorWedge P b * totalWedge v) := by sorry
