-- Prove2me | Theorems.hex_d5.hex_f8.Thm_GlobalTheory_Amp_AbsRangeUniform_abs_range_constants_first
-- name    : GlobalTheory.Amp.AbsRangeUniform.abs_range_constants_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:18:05.146026+00:00
-- url     : https://prove2.me/theorems/d5f8994e-62bd-5cd4-b42d-5a68f4e11563
-- title:
--   Abs Range Uniform: abs range constants first
-- statement:
--   The Abs Range Uniform construction uses the abs range constants first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AbsRangeConstantsFirst.lean#L11-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AbsRangeConstantsFirst.lean#L11-L84

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeFoldrMax
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbsRangeConstantsFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.AbsRange
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.AbsRangeUniform

theorem GlobalTheory.Amp.AbsRangeUniform.abs_range_constants_first : ∀ Cg cb Cu cT CT C1 CMo : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ m₀ : ℝ, ∀ Cn : ℝ,
    ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl C0 : ℝ), Big D large₂ Cl m₀ → MomIn D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 25 CMo →
      ABSr D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 C := by sorry
