-- Prove2me | Theorems.hex_bc.hex_0a.Thm_GlobalTheory_GaugeSdMain_selfDual_const
-- name    : GlobalTheory.GaugeSdMain.selfDual_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:27:07.136832+00:00
-- url     : https://prove2.me/theorems/bc0a6047-ae3e-5464-a01b-a196c4602995
-- title:
--   Gauge Sd Main: self Dual const
-- statement:
--   The Gauge Sd Main construction uses the self Dual const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSelfDualMeasureGlobalConstRankOnly.lean#L228-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSelfDualMeasureGlobalConstRankOnly.lean#L228-L291

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_e4.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyRealStatement
import Definitions.hex_23.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyRealStatement
import Definitions.hex_49.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VectorTupleProductMeasureTwoSidedActionStatement
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaHaarModulusCmFieldElementStatement
import Definitions.hex_60.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNormalizedLocalHaarSelfDualStatement
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualHaarMeasureInfiniteAdelesStatement
import Definitions.hex_59.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjointStatement
import Definitions.hex_c3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlaceStatement
import Definitions.hex_84.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSelfDualMeasureGlobalConstRankOnly
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeSdMain

theorem GlobalTheory.GaugeSdMain.selfDual_const : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ), ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ (ψ : AddChar (AF F) ℂ) (J : Matrix (Fin M) (Fin M) E), IsCharAF F ψ → IsHermND σ J → ∀ (μi : Measure (Fin 1 → Fin M → Ainf F ⊗[F] E)) (νi : Measure (Ainf F)) (μv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin M → Fv F v ⊗[F] E)) (νv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), SdW F E σ M J (Ainf F) (psiInf F ψ) 1 μi → SdR (Ainf F) (psiInf F ψ) νi → (∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) 1 (μv v)) → (∀ v, SdR (Fv F v) (psiV F ψ v) (νv v)) → ∃ (ri ti : ℝ≥0) (r t : HeightOneSpectrum (𝓞 F) → ℝ≥0), μi = ri • tupMeas s.lamI 1 M ∧ νi = ti • s.nuI ∧ (∀ v, μv v = r v • tupMeas (s.lamV v) 1 M) ∧ (∀ v, νv v = t v • s.nuV v) ∧ ri ≠ 0 ∧ ti ≠ 0 ∧ (∀ v, r v ≠ 0) ∧ (∀ v, t v ≠ 0) ∧ (Function.mulSupport fun v => r v / t v).Finite ∧ ri / ti * ∏ᶠ v, r v / t v = κ := by sorry
