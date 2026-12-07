-- Prove2me | Theorems.hex_78.hex_43.Thm_GlobalTheory_SplitLagrF_integral_mul_left
-- name    : GlobalTheory.SplitLagrF.integral_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:29.465726+00:00
-- url     : https://prove2.me/theorems/7843803f-f253-5feb-8350-1ea98fb83657
-- title:
--   Split Lagr F: integral mul left
-- statement:
--   The Split Lagr F construction uses the integral mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/IntegralCompAddEquiv.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/IntegralCompAddEquiv.lean#L35-L58

import Mathlib
import Definitions.hex_e9.hex_8d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_SmulMemConjHalf
import Definitions.hex_b5.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsCompactOfFinite
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierUniquenessOfOpenSubgroup
import Definitions.hex_90.hex_55.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralCompAddEquiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SplitLagrF
open GlobalTheory.SplitInvFormF GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {ξ₀ : E}

theorem GlobalTheory.SplitLagrF.integral_mul_left (e : AEF F E) [MeasurableSpace (conjHalf σ e nS nT)] [BorelSpace (conjHalf σ e nS nT)]
    [IsTopologicalAddGroup (WOF F E nS nT)]
    (μ : Measure (conjHalf σ e nS nT)) [μ.IsAddHaarMeasure] (M : Matrix (Fin nT) (Fin nT) (AF F ⊗[F] E))
    (hM : IsUnit M.det) : ∃ r : ℝ, 0 < r ∧ ∀ φ : WOF F E nS nT → ℂ,
      ∫ x : conjHalf σ e nS nT, φ (M * x.1) ∂μ = r * ∫ x : conjHalf σ e nS nT, φ x.1 ∂μ := by sorry
