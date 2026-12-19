-- Prove2me | Theorems.hex_54.hex_90.Thm_PositivityTheory_Xgn_SpecialFibreConnected_isConnected_closed
-- name    : PositivityTheory.Xgn.SpecialFibreConnected.isConnected_closed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:58.671312+00:00
-- url     : https://prove2.me/theorems/5490c60f-7340-502c-95f7-9e20c75cad47
-- title:
--   Special Fibre Connected: is Connected closed
-- statement:
--   The Special Fibre Connected construction uses the is Connected closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ZeroSetSpecialFibreConnected.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ZeroSetSpecialFibreConnected.lean#L77-L84

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_10.hex_1b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiConnected
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_81.hex_ac.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ZeroSetSpecialFibreConnected
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_36.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_IsBaseChangeAt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SpecialFibreConnected
attribute [local instance] GroundTheory.Arith.SchemeCoh.algebraOfOver
open GroundTheory.Arith.SchemeCoh

theorem PositivityTheory.Xgn.SpecialFibreConnected.isConnected_closed {Z : Scheme.{0}} {O : Type} [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
    (f : Z ⟶ Spec (CommRingCat.of O)) [IsProper f]
    (h : Function.Bijective (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)) :
    _root_.IsConnected (f ⁻¹' {IsLocalRing.closedPoint O}) := by sorry
