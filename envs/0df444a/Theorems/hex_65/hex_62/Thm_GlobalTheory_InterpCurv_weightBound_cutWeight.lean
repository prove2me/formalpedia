-- Prove2me | Theorems.hex_65.hex_62.Thm_GlobalTheory_InterpCurv_weightBound_cutWeight
-- name    : GlobalTheory.InterpCurv.weightBound_cutWeight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:01.443987+00:00
-- url     : https://prove2.me/theorems/6562ca18-f198-47ea-9070-0522962a1793
-- title:
--   Interp Curv: weight Bound cut Weight
-- statement:
--   The Interp Curv construction uses the weight Bound cut Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBound.lean#L107-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBound.lean#L107-L173

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv

theorem GlobalTheory.InterpCurv.weightBound_cutWeight : ∀ (Cμ CP κ : ℝ) (χ : ℝ → ℝ), 2 * Cμ + 2 < κ → IsCutoff χ →
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (U : Set (ι → ℂ)) (r : (ι → ℂ) → ℝ)
      (G : (ι → ℂ) → Matrix ι ι ℂ), 0 ≤ Cμ → IsOpen U → ContDiffOn ℝ ∞ r U →
      (∀ z ∈ U, Real.exp 1 ≤ r z) → (∀ z ∈ U, (G z).PosSemidef) →
      (∀ z ∈ U, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2))
        fun ξ η => CP * formOf (G z) ξ η) →
      (∀ z ∈ U, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (G z))) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, 2 ≤ R →
        WeightBound K Cμ U r (fun z => t * cutWeight χ κ R r z) G := by sorry
