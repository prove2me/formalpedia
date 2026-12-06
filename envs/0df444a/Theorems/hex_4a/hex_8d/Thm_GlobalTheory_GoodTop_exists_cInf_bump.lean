-- Prove2me | Theorems.hex_4a.hex_8d.Thm_GlobalTheory_GoodTop_exists_cInf_bump
-- name    : GlobalTheory.GoodTop.exists_cInf_bump
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:55:02.813344+00:00
-- url     : https://prove2.me/theorems/4a8d0a2f-1c17-5b72-9553-31e16076d20e
-- title:
--   Good Top: exists c Inf bump
-- statement:
--   The Good Top construction uses the exists c Inf bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothPartitionOfUnityComplexPoints.lean#L31-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothPartitionOfUnityComplexPoints.lean#L31-L73

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_07.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothPartitionOfUnityComplexPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop
variable {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F}

theorem GlobalTheory.GoodTop.exists_cInf_bump (y : CxPts X.str σ) {U : Set (CxPts X.str σ)} (hU : U ∈ 𝓝 y) :
    ∃ χ : CxPts X.str σ → ℝ, (∀ z, CInfAt χ z) ∧ (∀ z, 0 ≤ χ z) ∧ 0 < χ y ∧ tsupport χ ⊆ U := by sorry
