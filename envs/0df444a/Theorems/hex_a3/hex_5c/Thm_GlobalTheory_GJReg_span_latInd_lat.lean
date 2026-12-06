-- Prove2me | Theorems.hex_a3.hex_5c.Thm_GlobalTheory_GJReg_span_latInd_lat
-- name    : GlobalTheory.GJReg.span_latInd_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:27:01.081506+00:00
-- url     : https://prove2.me/theorems/a35ca295-a5ad-5d75-b33d-0d8598a38ffd
-- title:
--   GJReg: span lat Ind lat
-- statement:
--   The GJReg construction uses the span lat Ind lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L116-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalSchwartzLatticeCombination.lean#L116-L161

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_b7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupportStatement
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactorStatement
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletionStatement
import Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpanStatement
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatricesStatement
import Definitions.hex_ec.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GJReg
open SpanLat

theorem GlobalTheory.GJReg.span_latInd_lat : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (φ : Matrix (Fin n) (Fin n) k → ℂ), φ ∈ SB (Matrix (Fin n) (Fin n) k) →
    (∀ g ∈ KO k (Fin n), ∀ X, φ (g.val * X) = φ X) →
    ∃ (m : ℕ) (c : Fin m → ℂ) (h : Fin m → GL (Fin n) k), φ = ∑ i, c i • latInd (h i) := by sorry
