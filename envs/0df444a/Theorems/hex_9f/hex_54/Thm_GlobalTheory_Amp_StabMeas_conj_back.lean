-- Prove2me | Theorems.hex_9f.hex_54.Thm_GlobalTheory_Amp_StabMeas_conj_back
-- name    : GlobalTheory.Amp.StabMeas.conj_back
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:21:01.488861+00:00
-- url     : https://prove2.me/theorems/9f54c3d6-17cc-5e7c-acaf-744ec197aecf
-- title:
--   Stab Meas: conj back
-- statement:
--   The Stab Meas construction uses the conj back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerMeasureNormalisationSymm.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerMeasureNormalisationSymm.lean#L57-L59

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_b7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalFormStatement
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabMeas
variable {k r : ℕ}

theorem GlobalTheory.Amp.StabMeas.conj_back {a : Mat k r} (ha : IsUnit a.det) (s : Mat k r) : a * (a⁻¹ * s * a) * a⁻¹ = s := by sorry
