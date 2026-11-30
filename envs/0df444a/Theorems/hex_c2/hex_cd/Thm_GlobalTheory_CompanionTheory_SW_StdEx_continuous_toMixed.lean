-- Prove2me | Theorems.hex_c2.hex_cd.Thm_GlobalTheory_CompanionTheory_SW_StdEx_continuous_toMixed
-- name    : GlobalTheory.CompanionTheory.SW.StdEx.continuous_toMixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:55.643142+00:00
-- url     : https://prove2.me/theorems/c2cd2239-7548-5632-a0d2-1836348f2ddb
-- title:
--   Std Ex: continuous to Mixed
-- statement:
--   The Std Ex construction uses the continuous to Mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsStandardLocalMeasures.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsStandardLocalMeasures.lean#L29-L41

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.StdEx
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open NumberField.mixedEmbedding
open scoped TensorProduct ENNReal NNReal Matrix
variable (F : Type) [Field F] [NumberField F]
omit [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.StdEx.continuous_toMixed : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by sorry
