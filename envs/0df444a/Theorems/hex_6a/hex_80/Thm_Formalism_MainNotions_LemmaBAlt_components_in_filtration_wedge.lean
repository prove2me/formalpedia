-- Prove2me | Theorems.hex_6a.hex_80.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_wedge
-- name    : Formalism.MainNotions.LemmaBAlt.components_in_filtration_wedge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:17.27119+00:00
-- url     : https://prove2.me/theorems/6a80e95f-f85a-504f-b5fc-e807cc587588
-- title:
--   Lemma BAlt: components in filtration wedge
-- statement:
--   The Lemma BAlt construction uses the components in filtration wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L825-L830
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L825-L830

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
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)

theorem Formalism.MainNotions.LemmaBAlt.components_in_filtration_wedge {s : ℤ} {K : Finset (Fin n) → Q} (h : ComponentsInFiltration Fl s K) (m : Fin n) : ComponentsInFiltration Fl s (exteriorWedge Q m K) := by sorry
