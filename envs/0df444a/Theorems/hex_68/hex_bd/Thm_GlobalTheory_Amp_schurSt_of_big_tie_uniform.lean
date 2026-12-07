-- Prove2me | Theorems.hex_68.hex_bd.Thm_GlobalTheory_Amp_schurSt_of_big_tie_uniform
-- name    : GlobalTheory.Amp.schurSt_of_big_tie_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:33.398293+00:00
-- url     : https://prove2.me/theorems/68bd76ef-e9e6-5e0c-abb8-852ee08a37b8
-- title:
--   Amp: schur St of big tie uniform
-- statement:
--   The Amp construction uses the schur St of big tie uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmplitudeSchurBoundUniformConstants.lean#L15-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AmplitudeSchurBoundUniformConstants.lean#L15-L89

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
import Definitions.hex_eb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AmplitudeSchurBoundUniformConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp
open SchurBound

theorem GlobalTheory.Amp.schurSt_of_big_tie_uniform : ∀ Cg cb Cu cT CT C1 : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ m₀ : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl C0 : ℝ), Big D large₂ Cl m₀ → cdScaleTie D → BSch D large₂ C' Cl Cg cb Cu cT CT C0 → LocIn D large₂ C' Cl Cg cb Cu cT CT C0 → SchurSt D large₂ C' Cl Cg cb Cu cT CT C0 C1 C := by sorry
