-- Prove2me | Theorems.hex_6d.hex_d0.Thm_GlobalTheory_Amp_FibreVolumeGen_GG_unit
-- name    : GlobalTheory.Amp.FibreVolumeGen.GG_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:31:34.286238+00:00
-- url     : https://prove2.me/theorems/6dd07863-9f39-50a3-bc79-102c720c3fb4
-- title:
--   Fibre Volume Gen: GG unit
-- statement:
--   The Fibre Volume Gen construction uses the GG unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeTwoFlagsGeneralPosition.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeTwoFlagsGeneralPosition.lean#L26-L27

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_7c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreGramNumberNullAndCutoffIntegralBoundStatement
import Definitions.hex_e6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlag
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_8b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeTwoFlagsGeneralPosition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.FibreVolumeGen
variable {k r : ℕ}

theorem GlobalTheory.Amp.FibreVolumeGen.GG_unit {a : Mat k r} (ha : a ∈ GG k r) : IsUnit a.det := by sorry
