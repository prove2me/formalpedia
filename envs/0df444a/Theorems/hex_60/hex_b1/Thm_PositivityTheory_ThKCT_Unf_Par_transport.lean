-- Prove2me | Theorems.hex_60.hex_b1.Thm_PositivityTheory_ThKCT_Unf_Par_transport
-- name    : PositivityTheory.ThKCT.Unf.Par.transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:04.820868+00:00
-- url     : https://prove2.me/theorems/60b1902c-feea-506f-9192-f7d96386c297
-- title:
--   Par: transport
-- statement:
--   The Par construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfParH.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/UnfParH.lean#L16-L39

import Definitions.hex_c0.hex_e4.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfPar
import Definitions.hex_d8.hex_ea.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMod
import Definitions.hex_d3.hex_8d.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfAbs
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_c8.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarInvariantUnitaryActionStatement
import Definitions.hex_b7.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicAndBlockOneNondegenerateStatement
import Definitions.hex_ee.hex_11.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfParH
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology PositivityTheory.PlacePermOperatorBicommutantSpan
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.Doubling (absE)
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf

theorem PositivityTheory.ThKCT.Unf.Par.transport {G G' N H H' T : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [TopologicalSpace N]
    [MeasurableSpace N] [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H'] [CommGroup T] [TopologicalSpace T]
    {μN : Measure N} {nn : N → G} {ι : H →* G} {mm : T →* G} {χ : T →* ℝ≥0} (h : Par μN nn ι mm χ) (Φ : G ≃ₜ* G') (Ψ : H ≃ₜ* H') :
    Par μN (fun p => Φ (nn p)) ((Φ : G →* G').comp (ι.comp (Ψ.symm : H' →* H))) ((Φ : G →* G').comp mm) χ := by sorry
