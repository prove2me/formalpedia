-- Prove2me | Theorems.hex_6a.hex_03.Thm_GlobalTheory_CompBounds_core
-- name    : GlobalTheory.CompBounds.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:47.272879+00:00
-- url     : https://prove2.me/theorems/6a0329f2-519b-56e0-8868-c4a1b255ebf7
-- title:
--   Comp Bounds: core
-- statement:
--   The Comp Bounds construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L23-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscBoundaryDistanceEstimate.lean#L23-L71

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.CompBounds

theorem GlobalTheory.CompBounds.core {a b u₁ u₂ P t r S Cf C : ℝ} (hab : a ^ 2 + b ^ 2 = 4 * P * t ^ 2) (hP : 0 ≤ P)
    (hu : u₁ ^ 2 + u₂ ^ 2 ≤ Cf * S) (hS : 0 ≤ S) (hCf : 0 ≤ Cf) (hCfC : Cf ≤ C) (ht : 0 < t)
    (hr₁ : 2 * Real.pi * t ≤ r) (hr₂ : r ≤ 6 * Real.pi * t) (hr₃ : 1 ≤ r) :
    1 / Real.pi * (((-a + u₁) ^ 2 + (-b + u₂) ^ 2) / 4) / r ^ 2 ≤ P + C * S ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      δ * P / (36 * Real.pi ^ 3) - δ * C * S ≤ 1 / Real.pi * (((-a + u₁) ^ 2 + (-b + u₂) ^ 2) / 4) / r ^ 2 := by sorry
