-- Prove2me | Theorems.hex_8f.hex_88.Thm_GlobalTheory_InterpCurv_weightProfile_second_deriv
-- name    : GlobalTheory.InterpCurv.weightProfile_second_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:53:22.999928+00:00
-- url     : https://prove2.me/theorems/8f887770-8479-5467-b984-2b3b8f9d768f
-- title:
--   Interp Curv: weight Profile second deriv
-- statement:
--   The Interp Curv construction uses the weight Profile second deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L41-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivFormula.lean#L41-L101

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_87.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.weightProfile_second_deriv : ∀ (χ : ℝ → ℝ), IsCutoff χ → ∀ (κ L t u : ℝ), 0 < L → 0 < u → ContDiffAt ℝ 2 (weightProfile χ κ L t) u ∧ deriv (weightProfile χ κ L t) u = t * (deriv χ (u / L) / L * logisticFactor κ L u + χ (u / L) * (-κ * logisticFactor κ L u * (1 - logisticFactor κ L u))) ∧ deriv (deriv (weightProfile χ κ L t)) u = t * (deriv (deriv χ) (u / L) / L ^ 2 * logisticFactor κ L u + 2 * (deriv χ (u / L) / L) * (-κ * logisticFactor κ L u * (1 - logisticFactor κ L u)) + χ (u / L) * (κ ^ 2 * logisticFactor κ L u * (1 - logisticFactor κ L u) * (1 - 2 * logisticFactor κ L u))) := by sorry
