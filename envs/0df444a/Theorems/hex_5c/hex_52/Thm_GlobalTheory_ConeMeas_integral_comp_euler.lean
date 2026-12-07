-- Prove2me | Theorems.hex_5c.hex_52.Thm_GlobalTheory_ConeMeas_integral_comp_euler
-- name    : GlobalTheory.ConeMeas.integral_comp_euler
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:16:57.008511+00:00
-- url     : https://prove2.me/theorems/5c5269de-36ae-5108-8b19-56684b34bb8a
-- title:
--   Cone Meas: integral comp euler
-- statement:
--   The Cone Meas construction uses the integral comp euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianStabilizerNormalizedHaarFactor.lean#L24-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianStabilizerNormalizedHaarFactor.lean#L24-L122

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_7c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructureStatement
import Definitions.hex_43.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductHaarStatement
import Definitions.hex_78.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerNormalizedHaarRestrictedStatement
import Definitions.hex_f0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianStabilizerNormalizedHaarFactor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeMeas
open GlobalTheory.RestrMeas

theorem GlobalTheory.ConeMeas.integral_comp_euler : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n r s : ℕ} {X : Spc F E n}, B.IsGood σ → X.IsHerm σ B r s →
    ∀ {K : Subgroup (UA σ X.J)}, IsStab B K →
    ∀ (μK : Measure K) (μ : Measure (AE F E)ˣ), μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ (μKI : Measure (KAt K (evI F))) (μI : Measure (idelesAt E (evI F))), IsNormK K (evI F) μKI → μI.IsHaarMeasure →
    ∀ (μKv : ∀ v : Pl F, Measure (KAt K (evFin F v))) (μv : ∀ v : Pl F, Measure (idelesAt E (evFin F v))),
    (∀ v, IsNormK K (evFin F v) (μKv v)) → (∀ v, IsNormE E v (μv v)) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ (T : Finset (Pl F)) (H : UA σ X.J → (AE F E)ˣ → ℂ) (Q : Pl F → UA σ X.J → (AE F E)ˣ → ℂ)
      (g : Pl F → (AE F E)ˣ → ℂ),
      Integrable (fun p : KAt K (evI F) × idelesAt E (evI F) => H p.1.1 p.2.1) (μKI.prod μI) →
      (∀ k ∈ KAt K (evI F), Integrable (fun l : idelesAt E (evI F) => H k l.1) μI) →
      (∀ v ∈ T, Integrable (fun p : KAt K (evFin F v) × idelesAt E (evFin F v) => Q v p.1.1 p.2.1) ((μKv v).prod (μv v))) →
      (∀ v ∈ T, ∀ k ∈ KAt K (evFin F v), Integrable (fun l : idelesAt E (evFin F v) => Q v k l.1) (μv v)) →
      (∀ v ∉ T, ∀ l l' : (AE F E)ˣ, l ∈ idelesAt E (evFin F v) → l⁻¹ * l' ∈ unitsAt E v → g v l' = g v l) →
      (∀ᶠ v in cofinite, ∀ l ∈ unitsAt E v, g v l = 1) →
      (∀ v ∉ T, Integrable (fun l : idelesAt E (evFin F v) => g v l.1) (μv v)) →
      Summable (fun v : {v : Pl F // v ∉ T} => ∫ l : idelesAt E (evFin F v.1), ‖g v.1 l.1‖ ∂(μv v.1) - 1) →
      (∀ k : K, Integrable (fun l => H (compArch σ X.J k.1) (unitArch F E l) *
          (∏ v ∈ T, Q v (compAt σ X.J v k.1) (unitAt E v l)) * ∏ᶠ (v : Pl F) (_ : v ∉ T), g v (unitAt E v l)) μ) ∧
      Integrable (fun k : K => ∫ l, H (compArch σ X.J k.1) (unitArch F E l) *
          (∏ v ∈ T, Q v (compAt σ X.J v k.1) (unitAt E v l)) * ∏ᶠ (v : Pl F) (_ : v ∉ T), g v (unitAt E v l) ∂μ) μK ∧
      ∫ k : K, ∫ l, H (compArch σ X.J k.1) (unitArch F E l) *
          (∏ v ∈ T, Q v (compAt σ X.J v k.1) (unitAt E v l)) * ∏ᶠ (v : Pl F) (_ : v ∉ T), g v (unitAt E v l) ∂μ ∂μK =
        κ * (∫ k : KAt K (evI F), ∫ l : idelesAt E (evI F), H k.1 l.1 ∂μI ∂μKI) *
          (∏ v ∈ T, ∫ k : KAt K (evFin F v), ∫ l : idelesAt E (evFin F v), Q v k.1 l.1 ∂(μv v) ∂(μKv v)) *
          ∏' v : {v : Pl F // v ∉ T}, ∫ l : idelesAt E (evFin F v.1), g v.1 l.1 ∂(μv v.1) := by sorry
