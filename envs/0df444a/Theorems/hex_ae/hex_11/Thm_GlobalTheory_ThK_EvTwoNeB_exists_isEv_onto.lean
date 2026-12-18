-- Prove2me | Theorems.hex_ae.hex_11.Thm_GlobalTheory_ThK_EvTwoNeB_exists_isEv_onto
-- name    : GlobalTheory.ThK.EvTwoNeB.exists_isEv_onto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:32:40.552771+00:00
-- url     : https://prove2.me/theorems/ae11e229-fdd1-51a7-abd0-023e66c1fa72
-- title:
--   Ev Two Ne B: exists is Ev onto
-- statement:
--   The Ev Two Ne B construction uses the exists is Ev onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairPlaneDescent.lean#L127-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairPlaneDescent.lean#L127-L232

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_e1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtension
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_82.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneFactorStatement
import Definitions.hex_81.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitianStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_fb.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisHermitianUniqueStatement
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZeroStatement
import Definitions.hex_e1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchAStatement
import Definitions.hex_c9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMapStatement
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescent
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvTwoNeB

theorem GlobalTheory.ThK.EvTwoNeB.exists_isEv_onto : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E)
    {n d n₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} (M : Model σ X W) (Mb : Model σ X₁ W) {r s r' s' r₁ s₁ : ℕ}
    (H : Plane E n n₁) {j₀ j₁ : ℕ}, B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' → M.IsGood B.ψ →
    X₁.IsHerm σ B r₁ s₁ → Mb.IsGood B.ψ → H.IsAdapted σ B X X₁ j₀ j₁ →
    ∃ (S : Fn F n d →ₗ[ℂ] Fn F n₁ d) (ei : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d))
      (ev : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d → Fv F v) → ℂ),
      IsEv B M Mb H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} S ∧ Function.Surjective ei ∧
      (∀ v, ev v (M.vac v) = Mb.vac v) ∧
      ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = M.vac v) → S (pure f φ) = pure (ei f) fun v => ev v (φ v) := by sorry
