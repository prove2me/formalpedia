-- Prove2me | Theorems.hex_8f.hex_39.Thm_GlobalTheory_SmOfDeriv_contDiffAt_inv
-- name    : GlobalTheory.SmOfDeriv.contDiffAt_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:27:09.05103+00:00
-- url     : https://prove2.me/theorems/8f39cc7c-497a-5ff8-9ed2-8a3ac09f6157
-- title:
--   Sm Of Deriv: cont Diff At inv
-- statement:
--   The Sm Of Deriv construction uses the cont Diff At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmoothOfChartDerivativesAtIdentity.lean#L26-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmoothOfChartDerivativesAtIdentity.lean#L26-L47

import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open scoped ContDiff
open GlobalTheory GlobalTheory.SmOfDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.SmOfDeriv.contDiffAt_inv {z : Lie E a} (hz : z ∈ invSet E a) :
    ContDiffAt ℝ ∞ (fun x : Lie E a => toL (Matrix.of x)⁻¹) z := by sorry
