-- Prove2me | Theorems.hex_b7.hex_cc.Thm_GlobalTheory_T_max_multiplicity_lt_top
-- name    : GlobalTheory.T.max_multiplicity_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:54:05.311424+00:00
-- url     : https://prove2.me/theorems/b7ccaa51-fcf8-540b-952f-ff51b84be662
-- title:
--   T: max multiplicity lt top
-- statement:
--   The T construction uses the max multiplicity lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MaxMultiplicityLtTopStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MaxMultiplicityLtTopStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e5.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MaxMultiplicityLtTop
import Definitions.hex_f1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MaxSimplicialCellMultiplicityLtTopOfIsPolyFan
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_10.hex_36.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MaxMultiplicityLtTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.max_multiplicity_lt_top : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (φ : InvFun O), IsPolyFan bar q φ → maxMult bar q φ < ⊤ := by sorry
