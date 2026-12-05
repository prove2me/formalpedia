-- Prove2me | Theorems.hex_d4.hex_46.Thm_PositivityTheory_Xgn_SpecialFibreConnected_mem_range_of_isIntegral
-- name    : PositivityTheory.Xgn.SpecialFibreConnected.mem_range_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:43:13.846619+00:00
-- url     : https://prove2.me/theorems/d446cf56-8219-562a-81bd-49012c5793c5
-- title:
--   Special Fibre Connected: mem range of is Integral
-- statement:
--   The Special Fibre Connected construction uses the mem range of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ZeroSetSpecialFibreConnected.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ZeroSetSpecialFibreConnected.lean#L11-L25

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_10.hex_1b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiConnected
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Definitions.hex_81.hex_ac.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ZeroSetSpecialFibreConnected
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

theorem PositivityTheory.Xgn.SpecialFibreConnected.mem_range_of_isIntegral {O Ω : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field Ω]
    [Algebra O Ω] (hinj : Function.Injective (algebraMap O Ω)) (hc : ConstClosed O Ω) (a : Ω)
    (ha : IsIntegral O a) : ∃ o : O, algebraMap O Ω o = a := by sorry
