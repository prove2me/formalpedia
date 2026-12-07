-- Prove2me | Theorems.hex_c7.hex_87.Thm_PositivityTheory_SiegelWeilFormula_Densx_isomC
-- name    : PositivityTheory.SiegelWeilFormula.Densx.isomC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:59.432486+00:00
-- url     : https://prove2.me/theorems/c787ac24-6752-5512-89ae-598fb22bfcab
-- title:
--   Densx: isom C
-- statement:
--   The Densx construction uses the isom C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/IsomC.lean#L11-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/IsomC.lean#L11-L88

import Definitions.hex_a3.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_IsEulerProdConstIff
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_f3.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_IsomC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SWIsom
open scoped TensorProduct ENNReal NNReal Matrix

theorem PositivityTheory.SiegelWeilFormula.Densx.isomC : IsomC := by sorry
