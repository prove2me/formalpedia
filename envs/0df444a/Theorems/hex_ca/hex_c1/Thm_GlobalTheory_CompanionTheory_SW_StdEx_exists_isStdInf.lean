-- Prove2me | Theorems.hex_ca.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_StdEx_exists_isStdInf
-- name    : GlobalTheory.CompanionTheory.SW.StdEx.exists_isStdInf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:43:40.10805+00:00
-- url     : https://prove2.me/theorems/cac10099-10b9-547e-8d10-cc034b715a40
-- title:
--   Std Ex: exists is Std Inf
-- statement:
--   The Std Ex construction uses the exists is Std Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsStandardLocalMeasures.lean#L76-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsStandardLocalMeasures.lean#L76-L122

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

theorem GlobalTheory.CompanionTheory.SW.StdEx.exists_isStdInf : ∃ laminf : Measure (Ainf F), IsStdInf laminf := by sorry
