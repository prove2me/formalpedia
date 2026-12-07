-- Prove2me | Theorems.hex_7b.hex_64.Thm_GlobalTheory_ThK_LiftUnit_lift_reg
-- name    : GlobalTheory.ThK.LiftUnit.lift_reg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:35.189837+00:00
-- url     : https://prove2.me/theorems/7b64d38b-c9de-529a-9dcd-acc1af6b42dd
-- title:
--   Lift Unit: lift reg
-- statement:
--   The Lift Unit construction uses the lift reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffListProdMat.lean#L270-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffListProdMat.lean#L270-L331

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_78.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelic
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosure
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugate
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTopSmul
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariant
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_81.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffListProdMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftUnit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.LiftUnit.lift_reg {n m : ℕ} {J : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin m) (Fin m) E} [ContinuousMul (UA σ J)]
    {f : UA σ JW → ℂ} (hfc : Continuous f) (hdec : ∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖f h‖ * (qht h : ℝ) ^ N ≤ C)
    {μ : Measure (UA σ JW)} {𝓕 : Set (UA σ JW)} (hv : μ 𝓕 < ⊤) (N : ℕ) {θ : UA σ J → UA σ JW → ℂ}
    (hθc : Continuous fun x : UA σ J × UA σ JW => θ x.1 x.2)
    (hθb : ∃ (C : ℝ) (k : ℕ), ∀ g h, ‖θ g h‖ ≤ C * (ht g : ℝ) ^ N * (qht h : ℝ) ^ k) :
    (∀ g, IntegrableOn (fun h => f h * starRingEnd ℂ (θ g h)) 𝓕 μ) ∧
    Continuous (fun g => ∫ h in 𝓕, f h * starRingEnd ℂ (θ g h) ∂μ) ∧
    (∃ C : ℝ, ∀ g, ‖∫ h in 𝓕, f h * starRingEnd ℂ (θ g h) ∂μ‖ ≤ C * (ht g : ℝ) ^ N) ∧
    ∀ (θ₀ : UA σ J → UA σ JW → ℂ) (δ : ℝ → UA σ J), Continuous δ → (∀ s t, δ (s + t) = δ s * δ t) →
      (∀ g, IntegrableOn (fun h => f h * starRingEnd ℂ (θ₀ g h)) 𝓕 μ) →
      (∀ g h, HasDerivAt (fun t : ℝ => θ₀ (g * δ t) h) (θ g h) 0) → ∀ g,
      HasDerivAt (fun t : ℝ => ∫ h in 𝓕, f h * starRingEnd ℂ (θ₀ (g * δ t) h) ∂μ) (∫ h in 𝓕, f h * starRingEnd ℂ (θ g h) ∂μ) 0 := by sorry
