-- Prove2me | Theorems.hex_84.hex_68.Thm_Formalism_MainNotions_LemmaBAlt_componentsInFiltration_totalWedge
-- name    : Formalism.MainNotions.LemmaBAlt.componentsInFiltration_totalWedge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:25.297736+00:00
-- url     : https://prove2.me/theorems/846810ad-ccee-57ec-8499-519a0813255d
-- title:
--   Lemma BAlt: components In Filtration total Wedge
-- statement:
--   The Lemma BAlt construction uses the components In Filtration total Wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L839-L847
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L839-L847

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

theorem Formalism.MainNotions.LemmaBAlt.componentsInFiltration_totalWedge {s : ℤ} {K : Finset (Fin n) → Q} (v : Fin n → Q) (hv : ∀ m, v m ∈ Fl.F 0) (h : ComponentsInFiltration Fl s K) :
    ComponentsInFiltration Fl s (totalWedge v K) := by sorry
