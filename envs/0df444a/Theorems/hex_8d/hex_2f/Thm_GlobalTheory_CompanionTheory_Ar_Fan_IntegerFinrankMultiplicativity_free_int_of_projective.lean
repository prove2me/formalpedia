-- Prove2me | Theorems.hex_8d.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Fan_IntegerFinrankMultiplicativity_free_int_of_projective
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.free_int_of_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:07:35.931689+00:00
-- url     : https://prove2.me/theorems/8d2ff78a-c9d4-5164-aad2-1d16f2b37c35
-- title:
--   Integer Finrank Multiplicativity: free int of projective
-- statement:
--   The Integer Finrank Multiplicativity construction uses the free int of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L118-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierDimensionLabelBounded.lean#L118-L130

import Mathlib
import Definitions.hex_cb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBounded
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBounded
import Theorems.hex_47.hex_64.Thm_GlobalTheory_PolFan_free_int_of_projective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity

theorem GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.free_int_of_projective (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    {Y : Type} [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y] : Module.Free ℤ Y := by sorry
