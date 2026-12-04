-- Prove2me | Theorems.hex_73.hex_f0.Thm_GlobalTheory_ArchTens_Unfold_absLe_sqrt_pow
-- name    : GlobalTheory.ArchTens.Unfold.absLe_sqrt_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:32:12.171903+00:00
-- url     : https://prove2.me/theorems/73f08ec4-a779-557d-8198-d9de779a1e74
-- title:
--   Unfold: abs Le sqrt pow
-- statement:
--   The Unfold construction uses the abs Le sqrt pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L155-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L155-L171

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : D7} (σ : D.what₂.LL →+* ℂ)

theorem GlobalTheory.ArchTens.Unfold.absLe_sqrt_pow {q : ℕ} (hq : q ≠ 0) (h : ((Real.sqrt q : ℝ) : ℂ) ∈ Set.range D.what₂.embLL) (n : ℕ) :
    AbsLe σ (((Real.sqrt q : ℝ) : ℂ) ^ n) (n * (Real.log q / 2)) ∧
      AbsLe σ (((Real.sqrt q : ℝ) : ℂ) ^ n)⁻¹ (n * (Real.log q / 2)) := by sorry
