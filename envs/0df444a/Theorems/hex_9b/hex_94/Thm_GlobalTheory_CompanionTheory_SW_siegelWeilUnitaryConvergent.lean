-- Prove2me | Theorems.hex_9b.hex_94.Thm_GlobalTheory_CompanionTheory_SW_siegelWeilUnitaryConvergent
-- name    : GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:32.69703+00:00
-- url     : https://prove2.me/theorems/9b94a270-4196-5947-93b4-8412844b00bf
-- title:
--   SW: siegel Weil Unitary Convergent
-- statement:
--   The SW construction uses the siegel Weil Unitary Convergent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/Imports.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/Imports.lean#L10-L12

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_9c.hex_34.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryGroupFiniteVolume
import Definitions.hex_73.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelDensitiesOfHermitianFormStatement
import Definitions.hex_73.hex_d3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW

theorem GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent := by sorry
