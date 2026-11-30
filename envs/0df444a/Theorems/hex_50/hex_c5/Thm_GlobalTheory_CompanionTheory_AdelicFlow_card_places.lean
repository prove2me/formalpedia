-- Prove2me | Theorems.hex_50.hex_c5.Thm_GlobalTheory_CompanionTheory_AdelicFlow_card_places
-- name    : GlobalTheory.CompanionTheory.AdelicFlow.card_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:50:01.010714+00:00
-- url     : https://prove2.me/theorems/50c5179f-632d-5552-b9bf-751aea52c8e6
-- title:
--   Adelic Flow: card places
-- statement:
--   The Adelic Flow construction uses the card places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarScalingByRealIdele.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicHaarScalingByRealIdele.lean#L95-L98

import Mathlib
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_95.hex_e4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarScalingByRealIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicFlow
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdelicFlow.card_places [IsTotallyReal F] :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by sorry
