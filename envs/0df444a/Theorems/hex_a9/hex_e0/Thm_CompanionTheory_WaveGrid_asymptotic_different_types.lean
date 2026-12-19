-- Prove2me | Theorems.hex_a9.hex_e0.Thm_CompanionTheory_WaveGrid_asymptotic_different_types
-- name    : CompanionTheory.WaveGrid.asymptotic_different_types
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:52:12.410254+00:00
-- url     : https://prove2.me/theorems/a9e00497-0a91-5809-99d1-739874765a44
-- title:
--   Wave Grid: asymptotic different types
-- statement:
--   The Wave Grid construction uses the asymptotic different types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EndpointDifferentTypesThreshold.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EndpointDifferentTypesThreshold.lean#L11-L16

import Definitions.hex_c3.hex_32.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_NormalFormTopDomination
import Definitions.hex_86.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_UpdateEqUMinus
import Definitions.hex_51.hex_23.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimStepsOf
import Definitions.hex_50.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SmoothCoefficientBessel
import Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
import Theorems.hex_10.hex_7b.Thm_CompanionTheory_LimBd_Main_zuckDualT_of_zuckDual
import Theorems.hex_68.hex_93.Thm_CompanionTheory_LimBd_Main_zuckT_of_zuck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBPEq
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT zuckT_of_zuck zuckDualT_of_zuckDual)

theorem CompanionTheory.WaveGrid.asymptotic_different_types : AsmDiff := by sorry
