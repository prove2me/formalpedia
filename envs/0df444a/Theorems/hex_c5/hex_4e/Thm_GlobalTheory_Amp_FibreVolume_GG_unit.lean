-- Prove2me | Theorems.hex_c5.hex_4e.Thm_GlobalTheory_Amp_FibreVolume_GG_unit
-- name    : GlobalTheory.Amp.FibreVolume.GG_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:39.635877+00:00
-- url     : https://prove2.me/theorems/c54e242a-3973-519a-b70e-f918683c3b65
-- title:
--   Fibre Volume: GG unit
-- statement:
--   The Fibre Volume construction uses the GG unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeNormalFormStabiliser.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FibreVolumeNormalFormStabiliser.lean#L28-L28

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentGramNullAndFibreVolumeNormalFormStatement
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagGramNumberNormalizedInvarianceStatement
import Definitions.hex_a5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionIsotropicFlagStatement
import Definitions.hex_72.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagUnipotentLebesgueMeasureIsHaarOnStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_c7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreVolumeNormalFormStabiliser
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.FibreVolume
variable {k r : ℕ}

theorem GlobalTheory.Amp.FibreVolume.GG_unit {a : Mat k r} (ha : a ∈ GG k r) : IsUnit a.det := by sorry
